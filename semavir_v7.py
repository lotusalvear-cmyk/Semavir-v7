import tkinter as tk
from tkinter import messagebox, filedialog
import os, re, shutil, json, hashlib, difflib, queue, threading, ast, warnings
import sqlite3, math, subprocess
from collections import Counter
from datetime import datetime

# ast.parse puede avisar de detalles viejos del codigo ajeno que se revisa: no nos importa.
warnings.filterwarnings("ignore")

# --------------------------
# VERSION
# --------------------------
VERSION = "7.0"
APP_NOMBRE = "SEMAVIR v%s" % VERSION

# --------------------------
# COLORES WINDOWS CLASICO
# --------------------------
FONDO_VENTANA = "#C0C0C0"
RESALTE = "#FFFFFF"
SOMBRA_CLARA = "#DFDFDF"
SOMBRA_OSCURA = "#808080"
SOMBRA_NEGRA = "#000000"
BARRA_TITULO = "#000080"
FONDO_LISTA = "#FFFFFF"
TEXTO = "#000000"
COLOR_PROGRESO = "#2EAA2E"
FUENTE = ("Arial", 9)
FUENTE_NEGRITA = ("Arial", 9, "bold")

# --------------------------
# RUTAS FIJAS DEL PROYECTO
# (siempre junto al script, no importa desde donde se abra)
# --------------------------
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CARPETA_CUARENTENA = os.path.join(BASE_DIR, "cuarentena_mt")
CARPETA_REGISTROS = os.path.join(BASE_DIR, "registros")
ARCHIVO_BASE = os.path.join(BASE_DIR, "base_intenciones.json")
ARCHIVO_LISTA_BLANCA = os.path.join(BASE_DIR, "lista_blanca.json")
ARCHIVO_HASHES_MALOS = os.path.join(BASE_DIR, "lista_hashes_malos.txt")
ARCHIVO_PAQUETES = os.path.join(BASE_DIR, "paquetes_confiables.txt")
ARCHIVO_REGISTRO = os.path.join(CARPETA_REGISTROS, "historial.txt")
ARCHIVO_INDICE = os.path.join(CARPETA_CUARENTENA, "indice.json")   # v6: solo se usa para migrar
ARCHIVO_DB = os.path.join(BASE_DIR, "semavir.db")                   # v7: indice, lista blanca y hashes
CARPETA_RECUPERADOS = os.path.join(os.path.expanduser("~"), "SEMAVIR_recuperados")

TAM_MAX_ESCANEO = 1024 * 1024          # texto: no se leen mas de 1 MB por archivo
TAM_MAX_HASH = 32 * 1024 * 1024        # hash: archivos de hasta 32 MB (se lee por pedazos)
TAM_MAX_HISTORIAL = 1024 * 1024        # el historial rota al pasar de 1 MB
MAX_LINEAS_REGISTRO = 2000             # lineas que se conservan en la ventana
UMBRAL_SIMILITUD = 0.75
TAM_CABECERA = 8 * 1024                # primero se lee solo la cabecera: los binarios grandes no se leen enteros
TAM_HASH_PEQUENO = 2 * 1024 * 1024     # hash: todo archivo de hasta 2 MB; los mayores solo si parecen programas
TAM_MAX_FRASES = 256 * 1024            # el analisis de frases se hace en textos de hasta 256 KB
TAM_MAX_AST = 400 * 1024               # analisis de codigo Python real (ast) hasta 400 KB
TAM_MAX_IMPORTACION = 200 * 1024 * 1024  # tamano maximo de una lista de hashes a importar
MAX_HASHES = 5000000                   # hashes de malware en la base (viven en disco, no en RAM)
TAM_MAX_BINARIO = 1024 * 1024          # binarios ELF/PE: se leen hasta 1 MB para sacar strings
TAM_ENTROPIA = 64 * 1024               # la entropia se calcula sobre los primeros 64 KB
ENTROPIA_ALERTA = 7.6                  # bits por byte: arriba de esto parece empaquetado o cifrado
TAM_MAX_STRINGS = 256 * 1024           # tope de texto de strings que se analiza por binario
UMBRAL_PUNTAJE_BINARIO = 5             # puntaje minimo para marcar un binario por sus strings
TAM_MAX_ARRANQUE = 256 * 1024          # auditoria de arranque: no se leen mas de 256 KB por archivo
MSGS_POR_TICK = 300                    # mensajes que la ventana procesa por vuelta
UMBRAL_PUNTAJE = 4                     # puntaje minimo para marcar "combina comportamientos"
INTERVALO_VIGILANCIA = 30              # segundos entre revisiones en vivo

# Carpetas que no se pueden elegir para escanear (se compara la ruta exacta)
# Carpetas que no se pueden elegir para escanear (se compara la ruta normalizada, Linux y Windows)
_RAW_PROHIBIDAS = [
    "/", "/home", "/usr", "/etc", "/bin", "/sbin", "/boot", "/lib", "/lib64",
    "/var", "/sys", "/proc", "/dev", "/opt", "/root",
    r"C:\\", r"C:\Windows", r"C:\Program Files", r"C:\Program Files (x86)",
    r"C:\Users", r"C:\ProgramData", r"C:\System Volume Information"
]
CARPETAS_PROHIBIDAS = {os.path.normcase(os.path.normpath(p)) for p in _RAW_PROHIBIDAS}
# Todo lo que cuelga de estas carpetas se puede leer, pero SEMAVIR nunca lo mueve
_RAW_SISTEMA = [
    "/usr", "/etc", "/bin", "/sbin", "/boot", "/lib", "/lib64",
    "/var", "/sys", "/proc", "/dev", "/opt", "/root",
    r"C:\Windows", r"C:\Program Files", r"C:\Program Files (x86)", r"C:\ProgramData"
]
PREFIJOS_SISTEMA = [os.path.normcase(os.path.normpath(p)) for p in _RAW_SISTEMA]
ZONAS_RIESGO = ["/tmp", "/var/tmp", "/dev/shm"]
PREFIJOS_STDLIB = ["/usr/lib/python3", "/usr/lib64/python3", "/usr/local/lib/python3"]

os.makedirs(CARPETA_CUARENTENA, exist_ok=True)
os.makedirs(CARPETA_REGISTROS, exist_ok=True)

_LOCK = threading.RLock()

# --------------------------
# UTILIDADES JSON / HASH
# --------------------------
def cargar_json(ruta, defecto):
    """Lee un JSON. Si esta danado, guarda una copia .corrupto y devuelve el valor por defecto."""
    if not os.path.exists(ruta):
        return defecto
    try:
        with open(ruta, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        try:
            shutil.copy2(ruta, ruta + ".corrupto")
        except Exception:
            pass
        return defecto

def guardar_json(ruta, datos, durable=True):
    """Escritura atomica: si se corta la luz a mitad, el archivo viejo queda intacto.
    durable=False se salta el fsync (mas rapido) para datos que se pueden volver a generar."""
    tmp = ruta + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(datos, f, indent=2, ensure_ascii=False)
        f.flush()
        if durable:
            os.fsync(f.fileno())
    os.replace(tmp, ruta)

def hash_archivo(ruta, max_bytes=TAM_MAX_HASH):
    """SHA-256 del archivo, leido por pedazos (cuida la RAM). None si no se puede."""
    try:
        if os.path.getsize(ruta) > max_bytes:
            return None
        h = hashlib.sha256()
        with open(ruta, "rb") as f:
            while True:
                bloque = f.read(64 * 1024)
                if not bloque:
                    break
                h.update(bloque)
        return h.hexdigest()
    except Exception:
        return None

def escribir_historial(mensaje):
    with _LOCK:
        try:
            if os.path.exists(ARCHIVO_REGISTRO) and os.path.getsize(ARCHIVO_REGISTRO) > TAM_MAX_HISTORIAL:
                os.replace(ARCHIVO_REGISTRO, ARCHIVO_REGISTRO + ".1")
            with open(ARCHIVO_REGISTRO, "a", encoding="utf-8") as f:
                f.write("[" + datetime.now().strftime("%Y-%m-%d %H:%M:%S") + "] " + mensaje + "\n")
        except Exception:
            pass

# --------------------------
# BASE DE INTENCIONES MALICIOSAS (frases)
# --------------------------
BASE_POR_DEFECTO = {
    "borrar_archivos": [
        "borrar todos los documentos",
        "eliminar archivos del usuario",
        "destruir archivos de la carpeta personal"
    ],
    "modificar_sistema": [
        "cambiar configuraciones del sistema",
        "editar archivos de arranque"
    ],
    "propagarse": [
        "copiarse a si mismo",
        "replicarse en otras carpetas"
    ],
    "conexion_remota": [
        "conectarse a servidores externos",
        "enviar datos a internet sin permiso"
    ],
    "cifrar_bloquear": [
        "cifrar documentos del usuario",
        "bloquear acceso a los archivos"
    ]
}

def cargar_base():
    datos = cargar_json(ARCHIVO_BASE, None)
    if isinstance(datos, dict) and datos:
        return datos
    return {k: list(v) for k, v in BASE_POR_DEFECTO.items()}

base_intenciones = cargar_base()

def frases_a_texto(base):
    lineas = []
    for categoria, frases in base.items():
        for frase in frases:
            lineas.append(categoria + " | " + frase)
    return "\n".join(lineas)

def parsear_frases(texto):
    """Convierte lineas 'categoria | frase' en un diccionario. Devuelve (base, errores)."""
    base = {}
    errores = []
    for numero, linea in enumerate(texto.splitlines(), 1):
        linea = linea.strip()
        if not linea or linea.startswith("#"):
            continue
        partes = linea.split("|", 1)
        if len(partes) != 2 or not partes[0].strip() or not partes[1].strip():
            errores.append("Linea %d: usa el formato  categoria | frase" % numero)
            continue
        base.setdefault(partes[0].strip(), []).append(partes[1].strip())
    return base, errores

# --------------------------
# PATRONES DE CODIGO PELIGROSO
# Un programa normal puede usar una de estas cosas. Se marca como sospechoso
# si el puntaje de lo que aparece llega al umbral (ver PESOS_CATEGORIA), o si aparece un patron grave.
# --------------------------
PATRONES = {
    "borrar_archivos": [r"shutil\.rmtree", r"os\.(remove|unlink|rmdir)\s*\(", r"\brm\s+-[a-z]*r[a-z]*f?\b", r"\bdel\s+/[fqs]"],
    "modificar_sistema": [r"/etc/(passwd|shadow|rc\.local|crontab|fstab)", r"\bcrontab\b", r"systemctl\s+(enable|disable)", r"\.bashrc", r"autostart"],
    "propagarse": [r"shutil\.copy\w*\s*\(\s*(__file__|sys\.argv\[0\])", r"open\s*\(\s*__file__"],
    "conexion_remota": [r"socket\.socket", r"urllib\.request", r"requests\.(get|post)", r"\bnc\s+-e\b", r"/dev/tcp/"],
    "cifrar_bloquear": [r"Fernet", r"AES\.new", r"\.encrypt\s*\(", r"\bopenssl\s+enc\b", r"\bgpg\s+-c\b"],
    "ejecucion_oculta": [r"base64\.b64decode", r"\bexec\s*\(", r"eval\s*\(\s*(base64|compile|bytes)", r"chmod\s+\+x\s+/tmp"],
}

PATRONES_GRAVES = [
    (r"\brm\s+-rf\s+(/|~|\$HOME)(\s|$)", "intenta borrar todo el sistema o la carpeta personal"),
    (r"shutil\.rmtree\s*\(\s*os\.path\.expanduser\s*\(\s*['\"]~['\"]", "intenta borrar la carpeta personal"),
    (r"\bmkfs(\.\w+)?\s+/dev/", "intenta formatear un disco"),
    (r"\bdd\s+if=\S+\s+of=/dev/(sd|hd|nvme|mmcblk)", "intenta sobrescribir un disco"),
    (r"\b(curl|wget)\s+[^\n|]*\|\s*(sudo\s+)?(ba|z)?sh\b", "descarga y ejecuta codigo remoto"),
]

PATRON_DOBLE_EXTENSION = re.compile(
    r"\.(jpe?g|png|gif|bmp|pdf|docx?|xlsx?|txt|mp3|mp4|zip)\.(sh|py|exe|bat|scr|desktop|run|bin|jar)$",
    re.IGNORECASE)

PATRON_LANZADOR = re.compile(
    r"(/tmp/|/var/tmp/|/dev/shm/|(curl|wget)[^\n]*\|\s*(ba|z)?sh|base64|\bnc\s+-)",
    re.IGNORECASE)

PATRONES_COMPILADOS = {c: [re.compile(p, re.IGNORECASE) for p in ps] for c, ps in PATRONES.items()}
GRAVES_COMPILADOS = [(re.compile(p, re.IGNORECASE), m) for p, m in PATRONES_GRAVES]

# --------------------------
# PAQUETES CONFIABLES (librerias legitimas que usan red, borrado, etc.)
# Se comparan por NOMBRE EXACTO de carpeta dentro de site-packages o
# dist-packages, nunca por texto suelto dentro de la ruta. En esas carpetas
# solo se relajan las reglas de "combina categorias" y de frases; los
# patrones graves, los hashes de malware y las dobles extensiones se siguen
# revisando siempre.
# --------------------------
PAQUETES_BASE = [
    "speech_recognition", "urllib3", "PyInstaller", "requests", "six", "pip",
    "setuptools", "wheel", "certifi", "charset_normalizer", "idna", "numpy",
    "PIL", "Pillow", "pkg_resources", "_distutils_hack"
]

def normalizar_paquete(nombre):
    return re.sub(r"[-_.]+", "_", nombre.lower())

def cargar_paquetes_confiables():
    paquetes = {normalizar_paquete(p) for p in PAQUETES_BASE}
    try:
        with open(ARCHIVO_PAQUETES, "r", encoding="utf-8") as f:
            for linea in f:
                linea = linea.strip()
                if linea and not linea.startswith("#"):
                    paquetes.add(normalizar_paquete(linea.split()[0]))
    except Exception:
        pass
    return paquetes

def paquetes_a_texto():
    """Texto editable: solo los paquetes que agrego el usuario (los de base ya vienen incluidos)."""
    base = {normalizar_paquete(p) for p in PAQUETES_BASE}
    extra = []
    try:
        with open(ARCHIVO_PAQUETES, "r", encoding="utf-8") as f:
            for linea in f:
                linea = linea.strip()
                if linea and not linea.startswith("#") and normalizar_paquete(linea.split()[0]) not in base:
                    extra.append(linea)
    except Exception:
        pass
    return "\n".join(extra)

def guardar_paquetes(texto):
    lineas = ["# Un nombre de paquete por linea. Se suman a los que ya trae SEMAVIR."]
    for linea in texto.splitlines():
        linea = linea.strip()
        if linea and not linea.startswith("#"):
            lineas.append(linea.split()[0])
    with open(ARCHIVO_PAQUETES, "w", encoding="utf-8") as f:
        f.write("\n".join(lineas) + "\n")

def nombre_paquete_en_ruta(ruta):
    """Si la ruta esta dentro de site-packages/dist-packages devuelve el nombre del paquete."""
    partes = os.path.realpath(ruta).split(os.sep)
    for i, parte in enumerate(partes[:-1]):
        if parte in ("site-packages", "dist-packages") and i + 1 < len(partes):
            hijo = partes[i + 1]
            hijo = re.sub(r"\.(py|pyc|so|dist-info|egg-info|libs)$", "", hijo)
            return hijo.split("-")[0]
    return None

def es_stdlib_del_sistema(ruta):
    """Biblioteca estandar de Python instalada por el sistema: solo cuenta si pertenece a root."""
    real = os.path.realpath(ruta)
    if "site-packages" in real or "dist-packages" in real:
        return False
    if not any(real.startswith(p) for p in PREFIJOS_STDLIB):
        return False
    try:
        return os.stat(real).st_uid == 0
    except Exception:
        return False

def contexto_confiable(ruta, paquetes=None):
    """True si el archivo es parte de un paquete confiable o de la biblioteca estandar del sistema."""
    # Atajo: si la ruta no pasa por site-packages/dist-packages ni por la biblioteca estandar
    # del sistema, no hay nada que resolver (las rutas del escaneo ya vienen reales y sin enlaces).
    if ("site-packages" not in ruta and "dist-packages" not in ruta
            and not ruta.startswith(tuple(PREFIJOS_STDLIB))):
        return False
    if paquetes is None:
        paquetes = cargar_paquetes_confiables()
    nombre = nombre_paquete_en_ruta(ruta)
    if nombre is not None and normalizar_paquete(nombre) in paquetes:
        return True
    return es_stdlib_del_sistema(ruta)

# --------------------------
# FUNCION DE SIMILITUD (frases de la base contra lineas del archivo)
# --------------------------
def _preparar_frases(base):
    """Crea una sola vez los comparadores de frases: lo caro de difflib es crearlos, no usarlos."""
    comparadores = []
    for categoria, frases in list(base.items()):
        for frase in frases:
            sm = difflib.SequenceMatcher(None)
            sm.set_seq2(frase.lower())
            comparadores.append((categoria, sm))
    return comparadores

def buscar_frase(linea, comparadores, umbral=UMBRAL_SIMILITUD):
    """Compara una linea contra todas las frases. Devuelve (categoria, similitud) o None."""
    texto = linea.lower().strip()
    # Lineas muy cortas o muy largas no son frases comparables (y difflib se vuelve lento)
    if len(texto) < 12 or len(texto) > 120:
        return None
    for categoria, sm in comparadores:
        sm.set_seq1(texto)
        if sm.real_quick_ratio() < umbral or sm.quick_ratio() < umbral:
            continue
        valor = sm.ratio()
        if valor >= umbral:
            return categoria, valor
    return None

# Cuanto pesa cada comportamiento. Muchos programas normales borran archivos o usan la red,
# por eso esos pesan poco; ocultar ejecucion o copiarse a si mismo pesa mas.
PESOS_CATEGORIA = {
    "borrar_archivos": 1, "modificar_sistema": 2, "propagarse": 3,
    "conexion_remota": 1, "cifrar_bloquear": 2, "ejecucion_oculta": 3, "mineria": 3,
}
# Combinaciones tipicas de malware: suman puntos extra.
BONOS_COMBINACION = [
    (frozenset(["borrar_archivos", "cifrar_bloquear"]), 2),    # estilo ransomware
    (frozenset(["conexion_remota", "ejecucion_oculta"]), 1),   # descarga y ejecuta
    (frozenset(["propagarse", "modificar_sistema"]), 1),       # se copia y se instala
]

def calcular_puntaje(categorias):
    cats = set(categorias)
    total = sum(PESOS_CATEGORIA.get(c, 1) for c in cats)
    for combo, extra in BONOS_COMBINACION:
        if combo <= cats:
            total += extra
    return total

def categorias_por_regex(contenido):
    """Categorias de comportamiento segun patrones de texto (para scripts que no son Python)."""
    cats = []
    for cat, regs in PATRONES_COMPILADOS.items():
        if any(r.search(contenido) for r in regs):
            cats.append(cat)
    return cats

# --- Analisis de codigo Python REAL (ignora comentarios y docstrings) ---
_LLAMADAS_AST = {
    "borrar_archivos": frozenset(["shutil.rmtree", "os.remove", "os.unlink", "os.rmdir", "os.removedirs", "rmtree"]),
    "conexion_remota": frozenset(["socket.socket", "urllib.request.urlopen", "urllib.request.urlretrieve",
                                  "urlopen", "urlretrieve", "requests.get", "requests.post",
                                  "requests.put", "requests.request"]),
    "cifrar_bloquear": frozenset(["Fernet", "fernet.Fernet", "cryptography.fernet.Fernet", "AES.new"]),
    "ejecucion_oculta": frozenset(["base64.b64decode", "b64decode", "exec"]),
}
_FUNCIONES_SHELL = frozenset(["os.system", "os.popen", "subprocess.run", "subprocess.call", "subprocess.Popen",
                              "subprocess.check_call", "subprocess.check_output",
                              "subprocess.getoutput", "subprocess.getstatusoutput"])
_ARGS_EVAL = frozenset(["base64.b64decode", "b64decode", "compile", "bytes"])

def _nombre_punteado(nodo):
    """'os.path.join' para una llamada os.path.join(...); None si no es un nombre simple."""
    partes = []
    while isinstance(nodo, ast.Attribute):
        partes.append(nodo.attr)
        nodo = nodo.value
    if isinstance(nodo, ast.Name):
        partes.append(nodo.id)
        return ".".join(reversed(partes))
    return None

def _valor_cadena(nodo):
    """Texto de un literal de cadena (Python 3.6 usa Str, 3.8 o mas usa Constant)."""
    nombre = type(nodo).__name__
    if nombre == "Str":
        return nodo.s
    if nombre == "Constant" and isinstance(nodo.value, str):
        return nodo.value
    return None

def _es_archivo_propio(nodo):
    if isinstance(nodo, ast.Name) and nodo.id == "__file__":
        return True
    return isinstance(nodo, ast.Subscript) and _nombre_punteado(nodo.value) == "sys.argv"

def categorias_por_ast(arbol):
    """Categorias de comportamiento segun las llamadas que el codigo hace de verdad."""
    cats = set()
    nodos = list(ast.walk(arbol))
    docstrings = set()
    for nodo in nodos:
        if isinstance(nodo, ast.Expr) and _valor_cadena(nodo.value) is not None:
            docstrings.add(id(nodo.value))
    cadenas = []
    cadenas_shell = []
    for nodo in nodos:
        valor = _valor_cadena(nodo)
        if valor is not None and id(nodo) not in docstrings:
            cadenas.append(valor)
        if not isinstance(nodo, ast.Call):
            continue
        if isinstance(nodo.func, ast.Attribute) and nodo.func.attr == "encrypt":
            cats.add("cifrar_bloquear")
        nombre = _nombre_punteado(nodo.func)
        if nombre is None:
            continue
        for cat, nombres in _LLAMADAS_AST.items():
            if nombre in nombres:
                cats.add(cat)
        if nodo.args:
            primero = nodo.args[0]
            if nombre.startswith("shutil.copy") and _es_archivo_propio(primero):
                cats.add("propagarse")
            if nombre == "open" and isinstance(primero, ast.Name) and primero.id == "__file__":
                cats.add("propagarse")
            if (nombre == "eval" and isinstance(primero, ast.Call)
                    and _nombre_punteado(primero.func) in _ARGS_EVAL):
                cats.add("ejecucion_oculta")
        if nombre in _FUNCIONES_SHELL:
            for sub in ast.walk(nodo):
                v = _valor_cadena(sub)
                if v:
                    cadenas_shell.append(v)
    if cadenas_shell:
        cats.update(categorias_por_regex("\n".join(cadenas_shell)))
    if cadenas:
        texto = "\n".join(cadenas)
        if any(r.search(texto) for r in PATRONES_COMPILADOS["modificar_sistema"]):
            cats.add("modificar_sistema")
    return cats

def analizar_texto(contenido, relajado=False, es_python=False):
    """Devuelve un texto con el motivo si es sospechoso, o None.
    Con relajado=True (paquete confiable) solo se aplican los patrones graves."""
    for rx, motivo in GRAVES_COMPILADOS:
        if rx.search(contenido):
            return "Patron grave: " + motivo
    if relajado:
        return None

    categorias = None
    if es_python and len(contenido) <= TAM_MAX_AST:
        try:
            encontradas = categorias_por_ast(ast.parse(contenido))
            categorias = [c for c in PATRONES if c in encontradas]
        except Exception:
            categorias = None   # sintaxis de otra version de Python, poca memoria, etc.
    if categorias is None:
        categorias = categorias_por_regex(contenido)
    puntaje = calcular_puntaje(categorias)
    if puntaje >= UMBRAL_PUNTAJE:
        return "Combina comportamientos riesgosos: %s (puntaje %d)" % (", ".join(categorias), puntaje)

    if len(contenido) <= TAM_MAX_FRASES:
        comparadores = _preparar_frases(base_intenciones)
        vistas = set()
        for linea in contenido.splitlines():
            if linea in vistas:
                continue
            vistas.add(linea)
            hallada = buscar_frase(linea, comparadores)
            if hallada:
                return "Frase sospechosa (%s, %d%%)" % (hallada[0], int(hallada[1] * 100))
    return None

def analizar_lanzador(contenido):
    """Revisa las lineas Exec= de un archivo .desktop (lanzadores y autostart)."""
    for linea in contenido.splitlines():
        if linea.strip().lower().startswith("exec=") and PATRON_LANZADOR.search(linea):
            return "Lanzador sospechoso: " + linea.strip()[:80]
    return None

def en_zona_riesgo(ruta):
    real = os.path.realpath(ruta)
    return any(real.startswith(z + "/") for z in ZONAS_RIESGO)

def es_ruta_sistema(ruta):
    """True si la ruta es del sistema operativo (SEMAVIR puede leerla pero nunca moverla)."""
    real = os.path.normcase(os.path.realpath(ruta))
    var_tmp = os.path.normcase(os.path.realpath("/var/tmp"))
    if real == var_tmp or real.startswith(var_tmp + os.sep):
        return False
    return any(real == p or real.startswith(p + os.sep) for p in PREFIJOS_SISTEMA)

# --------------------------
# BASE DE DATOS SQLITE (semavir.db)
# Reemplaza a indice.json, lista_blanca.json y al set() de hashes en memoria.
# Cada operacion abre y cierra su propia conexion: no hay estado compartido entre hilos y la
# RAM que se usa es la de la consulta, no la del total de datos.
# --------------------------
ESQUEMA = """
CREATE TABLE IF NOT EXISTS hashes_malos (hash BLOB PRIMARY KEY) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS lista_blanca (hash TEXT PRIMARY KEY, ruta TEXT, fecha TEXT) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS indice (clave TEXT PRIMARY KEY, estado TEXT, origen TEXT, motivo TEXT, hash TEXT, fecha TEXT);
CREATE TABLE IF NOT EXISTS meta (clave TEXT PRIMARY KEY, valor TEXT) WITHOUT ROWID;
"""

AVISOS_INICIO = []   # mensajes de migracion que la ventana muestra al arrancar

def _conectar(durable=True):
    con = sqlite3.connect(ARCHIVO_DB, timeout=20)
    try:
        con.execute("PRAGMA synchronous=%s" % ("FULL" if durable else "NORMAL"))
        con.execute("PRAGMA cache_size=-1024")   # ~1 MB de cache: cuida la RAM
    except sqlite3.Error:
        pass
    return con

def _escribir(sql, params=(), durable=True):
    con = _conectar(durable)
    try:
        with con:
            return con.execute(sql, params).rowcount
    finally:
        con.close()

def _insertar_muchos(sql, filas):
    con = _conectar()
    try:
        with con:
            con.executemany(sql, filas)
    finally:
        con.close()

def _leer(sql, params=()):
    con = _conectar()
    try:
        return con.execute(sql, params).fetchall()
    finally:
        con.close()

def _meta_leer(clave):
    filas = _leer("SELECT valor FROM meta WHERE clave=?", (clave,))
    return filas[0][0] if filas else None

def _meta_escribir(clave, valor):
    _escribir("INSERT OR REPLACE INTO meta (clave, valor) VALUES (?, ?)", (clave, valor))

def iniciar_db():
    """Crea las tablas. Si el archivo esta danado, lo aparta como .corrupto y arranca de cero
    (reconciliar_indice recupera despues lo que haya en la carpeta de cuarentena)."""
    for intento in (1, 2):
        try:
            con = _conectar()
            try:
                try:
                    con.execute("PRAGMA journal_mode=WAL")   # menos escrituras en disco lento
                except sqlite3.Error:
                    pass
                con.executescript(ESQUEMA)
                con.execute("SELECT count(*) FROM indice").fetchone()
            finally:
                con.close()
            return
        except sqlite3.DatabaseError as e:
            texto = str(e).lower()
            if intento == 2 or not ("malformed" in texto or "not a database" in texto):
                raise
            try:
                os.replace(ARCHIVO_DB, ARCHIVO_DB + ".corrupto")
            except OSError:
                pass
            for sufijo in ("-wal", "-shm", "-journal"):
                try:
                    os.remove(ARCHIVO_DB + sufijo)
                except OSError:
                    pass
            AVISOS_INICIO.append("La base de datos estaba danada: se aparto como semavir.db.corrupto y se creo una nueva.")

def _renombrar_migrado(ruta):
    try:
        os.replace(ruta, ruta + ".migrado")
    except OSError:
        pass

def migrar_archivos_viejos():
    """Una sola vez: pasa lista_blanca.json e indice.json (v6) a SQLite. Los JSON quedan como .migrado."""
    with _LOCK:
        try:
            if os.path.exists(ARCHIVO_LISTA_BLANCA):
                datos = cargar_json(ARCHIVO_LISTA_BLANCA, {})
                filas = []
                if isinstance(datos, dict):
                    for h, info in datos.items():
                        if isinstance(info, dict):
                            filas.append((h, info.get("ruta", "?"), info.get("fecha", "")))
                _insertar_muchos("INSERT OR IGNORE INTO lista_blanca (hash, ruta, fecha) VALUES (?, ?, ?)", filas)
                _renombrar_migrado(ARCHIVO_LISTA_BLANCA)
                AVISOS_INICIO.append("Lista blanca migrada a SQLite: %d entradas (el JSON viejo quedo como .migrado)." % len(filas))
        except Exception as e:
            AVISOS_INICIO.append("No se pudo migrar la lista blanca (se reintenta al abrir de nuevo): " + str(e))
        try:
            if os.path.exists(ARCHIVO_INDICE):
                datos = cargar_json(ARCHIVO_INDICE, {})
                filas = []
                if isinstance(datos, dict):
                    for clave, info in datos.items():
                        if isinstance(info, dict):
                            filas.append((clave, info.get("estado", "cuarentena"), info.get("origen", ""),
                                          info.get("motivo", ""), info.get("hash"), info.get("fecha", "")))
                _insertar_muchos("INSERT OR IGNORE INTO indice (clave, estado, origen, motivo, hash, fecha) "
                                 "VALUES (?, ?, ?, ?, ?, ?)", filas)
                _renombrar_migrado(ARCHIVO_INDICE)
                AVISOS_INICIO.append("Indice de cuarentena migrado a SQLite: %d elementos (el JSON viejo quedo como .migrado)." % len(filas))
        except Exception as e:
            AVISOS_INICIO.append("No se pudo migrar el indice (se reintenta al abrir de nuevo): " + str(e))

# --------------------------
# LISTA BLANCA POR HASH (archivos que el usuario marco como seguros)
# --------------------------
def cargar_lista_blanca():
    """{hash: {'ruta':..., 'fecha':...}}. Es chica (la arma el usuario a mano)."""
    return {h: {"ruta": r, "fecha": f}
            for h, r, f in _leer("SELECT hash, ruta, fecha FROM lista_blanca ORDER BY fecha, hash")}

def agregar_lista_blanca(hash_hex, ruta):
    _escribir("INSERT OR REPLACE INTO lista_blanca (hash, ruta, fecha) VALUES (?, ?, ?)",
              (hash_hex, ruta, datetime.now().strftime("%Y-%m-%d %H:%M")))

def quitar_lista_blanca(hash_hex):
    _escribir("DELETE FROM lista_blanca WHERE hash=?", (hash_hex,))

def esta_en_lista_blanca(hash_hex):
    return bool(hash_hex) and bool(_leer("SELECT 1 FROM lista_blanca WHERE hash=? LIMIT 1", (hash_hex,)))

# --------------------------
# HASHES DE MALWARE CONOCIDO (SHA-256 guardados como 32 bytes en una tabla indexada)
# --------------------------
_RX_SHA256 = re.compile(r"\b[0-9a-fA-F]{64}\b")

class BaseHashes(object):
    """Hace de set() de hashes pero consulta SQLite en disco: casi no usa RAM.
    Se crea y se usa dentro del mismo hilo (una conexion por hilo)."""
    def __init__(self):
        self.con = _conectar(durable=False)
        try:
            self.hay = self.con.execute("SELECT 1 FROM hashes_malos LIMIT 1").fetchone() is not None
        except sqlite3.Error:
            self.hay = False

    def __bool__(self):
        return self.hay

    def __contains__(self, hash_hex):
        try:
            fila = self.con.execute("SELECT 1 FROM hashes_malos WHERE hash=?",
                                    (bytes.fromhex(hash_hex),)).fetchone()
            return fila is not None
        except (ValueError, TypeError, sqlite3.Error):
            return False

    def cerrar(self):
        try:
            self.con.close()
        except Exception:
            pass

def contar_hashes():
    return _leer("SELECT count(*) FROM hashes_malos")[0][0]

def _volcar_hashes(ruta):
    """Lee un archivo de texto o csv linea por linea y suma sus SHA-256 a la base, por lotes
    (no se carga el archivo en memoria). Devuelve (nuevos, limite_alcanzado)."""
    con = _conectar()
    try:
        inicial = con.execute("SELECT count(*) FROM hashes_malos").fetchone()[0]
        antes = con.total_changes
        lote = []
        limite = False
        with open(ruta, "r", encoding="utf-8", errors="ignore") as f:
            for linea in f:
                if linea.lstrip().startswith("#"):
                    continue
                for h in _RX_SHA256.findall(linea):
                    lote.append((bytes.fromhex(h),))
                if len(lote) >= 5000:
                    with con:
                        con.executemany("INSERT OR IGNORE INTO hashes_malos (hash) VALUES (?)", lote)
                    lote = []
                    if inicial + (con.total_changes - antes) >= MAX_HASHES:
                        limite = True
                        break
        if lote and not limite:
            with con:
                con.executemany("INSERT OR IGNORE INTO hashes_malos (hash) VALUES (?)", lote)
        return con.total_changes - antes, limite
    finally:
        con.close()

def sincronizar_hashes_txt():
    """Si lista_hashes_malos.txt cambio desde la ultima vez, suma sus hashes a la base.
    Asi se sigue pudiendo pegar hashes a mano en el .txt, como en la v6."""
    try:
        st = os.stat(ARCHIVO_HASHES_MALOS)
    except OSError:
        return 0
    firma = "%d:%d" % (int(st.st_mtime), st.st_size)
    if _meta_leer("firma_hashes_txt") == firma:
        return 0
    nuevos, _ = _volcar_hashes(ARCHIVO_HASHES_MALOS)
    _meta_escribir("firma_hashes_txt", firma)
    return nuevos

def importar_hashes(ruta):
    """Suma a la base los SHA-256 (64 caracteres hexadecimales) que haya en un archivo de
    texto o csv que descargaste vos. SEMAVIR nunca se conecta a internet.
    Devuelve (nuevos, total)."""
    if os.path.getsize(ruta) > TAM_MAX_IMPORTACION:
        raise ValueError("El archivo es demasiado grande.")
    with _LOCK:
        nuevos, _ = _volcar_hashes(ruta)
        return nuevos, contar_hashes()

def estadisticas_db():
    return {
        "hashes": contar_hashes(),
        "lista_blanca": _leer("SELECT count(*) FROM lista_blanca")[0][0],
        "cuarentena": _leer("SELECT count(*) FROM indice WHERE estado='cuarentena'")[0][0],
        "pendientes": _leer("SELECT count(*) FROM indice WHERE estado='pendiente'")[0][0],
        "tamanio": os.path.getsize(ARCHIVO_DB) if os.path.exists(ARCHIVO_DB) else 0,
    }

def crear_archivos_de_apoyo():
    if not os.path.exists(ARCHIVO_HASHES_MALOS):
        try:
            with open(ARCHIVO_HASHES_MALOS, "w", encoding="utf-8") as f:
                f.write("# Pega aca un SHA-256 por linea de malware conocido.\n"
                        "# Al escanear, SEMAVIR pasa a su base de datos los que sean nuevos.\n"
                        "# Ejemplo de linea:  e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  nombre\n")
        except Exception:
            pass
    if not os.path.exists(ARCHIVO_PAQUETES):
        try:
            guardar_paquetes("")
        except Exception:
            pass

crear_archivos_de_apoyo()
iniciar_db()
migrar_archivos_viejos()
try:
    _nuevos_txt = sincronizar_hashes_txt()
    if _nuevos_txt:
        AVISOS_INICIO.append("Hashes de lista_hashes_malos.txt pasados a la base: %d nuevos." % _nuevos_txt)
except Exception as _e:
    AVISOS_INICIO.append("No se pudo leer lista_hashes_malos.txt: " + str(_e))

# --------------------------
# ANALISIS DE BINARIOS (ELF, PE): entropia de Shannon + extraccion de strings
# - Binario en claro: sus strings (URLs, rutas criticas, comandos) pasan por los mismos
#   patrones graves y de combinacion que los scripts.
# - Binario empaquetado o cifrado (UPX y similares) para esconder esos strings: lo delata la
#   entropia de sus primeros 64 KB.
# --------------------------
_RX_STR_ASCII = re.compile(rb"[\x20-\x7e]{6,}")
_RX_STR_UTF16 = re.compile(rb"(?:[\x20-\x7e]\x00){6,}")

PATRONES_BINARIO = {
    "conexion_remota": [r"https?://\d{1,3}(\.\d{1,3}){3}", r"/dev/tcp/", r"\bnc\s+-e\b"],
    "modificar_sistema": [r"/etc/(passwd|shadow|rc\.local|crontab)", r"systemctl\s+(enable|disable)",
                          r"\.bashrc", r"autostart"],
    "ejecucion_oculta": [r"chmod\s+\+x\s+/(tmp|var/tmp|dev/shm)", r"/tmp/\.\w+", r"base64\s+(-d|--decode)"],
    "borrar_archivos": [r"\brm\s+-[a-z]*r[a-z]*f"],
    "cifrar_bloquear": [r"\bopenssl\s+enc\b", r"\bgpg\s+-c\b"],
}
PATRONES_BINARIO_GRAVES = [
    (r"stratum\+tcp://", "contiene la direccion de un pool de mineria de criptomonedas"),
    (r"\bxmrig\b", "menciona un minero de criptomonedas (xmrig)"),
]
PATRONES_BIN_COMPILADOS = {c: [re.compile(p, re.IGNORECASE) for p in ps] for c, ps in PATRONES_BINARIO.items()}
GRAVES_BIN_COMPILADOS = [(re.compile(p, re.IGNORECASE), m) for p, m in PATRONES_BINARIO_GRAVES]

def entropia_shannon(datos):
    """Bits por byte, de 0.0 a 8.0. Texto ~4-5, codigo maquina ~5-6.5, comprimido o cifrado > 7.5."""
    n = len(datos)
    if n == 0:
        return 0.0
    total = 0.0
    for cuenta in Counter(datos).values():
        p = cuenta / float(n)
        total -= p * math.log(p, 2)
    return total

def extraer_strings(datos, tope=TAM_MAX_STRINGS):
    """Secuencias de 6 o mas caracteres imprimibles, en ASCII y en UTF-16 (Windows).
    Corta al juntar `tope` caracteres, para no llenar la RAM con binarios enormes."""
    salida = []
    usado = 0
    for rx, codec in ((_RX_STR_ASCII, "ascii"), (_RX_STR_UTF16, "utf-16-le")):
        for m in rx.finditer(datos):
            s = m.group().decode(codec, errors="ignore")
            salida.append(s)
            usado += len(s) + 1
            if usado >= tope:
                return salida
    return salida

def analizar_binario(ruta, paquetes=None):
    """Para ELF y PE. Devuelve el motivo o None.
    - Archivos del sistema: no se analizan (traen miles de strings legitimos; ademas SEMAVIR
      no los mueve). Un binario del sistema cambiado lo delata el hash de malware.
    - Paquetes confiables: solo patrones graves en sus strings."""
    if es_ruta_sistema(ruta):
        return None
    try:
        with open(ruta, "rb") as f:
            muestra = f.read(TAM_MAX_BINARIO)
    except Exception:
        return None
    relajado = contexto_confiable(ruta, paquetes)
    texto = "\n".join(extraer_strings(muestra))

    for rx, motivo in GRAVES_COMPILADOS + GRAVES_BIN_COMPILADOS:
        if rx.search(texto):
            return "Binario con strings graves: " + motivo
    if relajado:
        return None

    if len(muestra) >= 4096:
        ent = entropia_shannon(muestra[:TAM_ENTROPIA])
        if ent > ENTROPIA_ALERTA:
            return "Binario empaquetado o cifrado (entropia %.2f de 8.00)" % ent
    if b"UPX!" in muestra[:4096] or b"UPX0" in muestra[:1024]:
        return "Binario empaquetado con UPX"

    categorias = [c for c, regs in PATRONES_BIN_COMPILADOS.items() if any(r.search(texto) for r in regs)]
    puntaje = calcular_puntaje(categorias)
    if puntaje >= UMBRAL_PUNTAJE_BINARIO:
        return "Binario con strings que combinan comportamientos riesgosos: %s (puntaje %d)" % (
            ", ".join(categorias), puntaje)
    return None

# --------------------------
# ESCANEAR UN ARCHIVO
# --------------------------
def escanear_archivo(ruta_archivo, hashes_malos=None, paquetes=None):
    """Devuelve (motivo, hash). motivo es None si el archivo parece limpio
    o si el usuario ya lo marco como seguro."""
    try:
        if os.path.islink(ruta_archivo) or not os.path.isfile(ruta_archivo):
            return None, None
        info = os.stat(ruta_archivo)
        with open(ruta_archivo, "rb") as f:
            # Primero solo la cabecera: los binarios grandes (videos, imagenes, programas) no se leen enteros.
            datos = f.read(TAM_CABECERA)
            es_texto = (b"\x00" not in datos) and info.st_size <= TAM_MAX_ESCANEO
            if es_texto and len(datos) < info.st_size:
                datos += f.read(TAM_MAX_ESCANEO - len(datos))
                es_texto = b"\x00" not in datos
    except Exception:
        return None, None

    nombre = os.path.basename(ruta_archivo)
    motivo = None
    hash_hex = None

    # 1. Coincidencia exacta con malware conocido. El hash se calcula solo donde vale la pena:
    #    archivos chicos y programas, no cada foto o video grande.
    if hashes_malos:
        parece_programa = datos[:4] == b"\x7fELF" or datos[:2] in (b"MZ", b"#!") or bool(info.st_mode & 0o111)
        if info.st_size <= TAM_HASH_PEQUENO or parece_programa:
            hash_hex = hash_archivo(ruta_archivo)
            if hash_hex and hash_hex in hashes_malos:
                motivo = "Coincide con un malware conocido (hash SHA-256)"

    # 2. Doble extension enganosa
    if not motivo and PATRON_DOBLE_EXTENSION.search(nombre):
        motivo = "Doble extension enganosa: " + nombre

    # 3. Ejecutable binario en carpeta temporal
    if not motivo and datos[:4] == b"\x7fELF" and (info.st_mode & 0o111) and en_zona_riesgo(ruta_archivo):
        motivo = "Ejecutable binario dentro de una carpeta temporal"

    # 4. Binarios ELF / PE: strings + entropia (v7)
    if not motivo and (datos[:4] == b"\x7fELF" or (datos[:2] == b"MZ" and not es_texto)):
        motivo = analizar_binario(ruta_archivo, paquetes)

    # 5. Analisis de texto (solo archivos de texto de hasta 1 MB)
    if not motivo and es_texto:
        contenido = datos.decode("utf-8", errors="ignore")
        if nombre.lower().endswith(".desktop"):
            motivo = analizar_lanzador(contenido)
        if not motivo:
            relajado = contexto_confiable(ruta_archivo, paquetes)
            es_python = (nombre.lower().endswith((".py", ".pyw"))
                         or (datos[:2] == b"#!" and b"python" in datos[:100]))
            motivo = analizar_texto(contenido, relajado, es_python)

    if not motivo:
        return None, hash_hex

    # Lista blanca: si el usuario ya lo marco como seguro, no se vuelve a marcar
    if hash_hex is None:
        hash_hex = hash_archivo(ruta_archivo)
    if esta_en_lista_blanca(hash_hex):
        return None, hash_hex
    return motivo, hash_hex

# --------------------------
# INDICE: archivos en cuarentena y sospechosos pendientes de revision (tabla `indice` de SQLite)
# --------------------------
def _fila_a_info(fila):
    return {"estado": fila[1], "origen": fila[2], "motivo": fila[3], "hash": fila[4], "fecha": fila[5]}

def cargar_indice():
    """Todo el indice como {clave: info}. Es chico: solo guarda hallazgos, no archivos revisados."""
    filas = _leer("SELECT clave, estado, origen, motivo, hash, fecha FROM indice ORDER BY rowid")
    return {f[0]: _fila_a_info(f) for f in filas}

def obtener_item(clave):
    """Datos de un solo elemento del indice, o None."""
    filas = _leer("SELECT clave, estado, origen, motivo, hash, fecha FROM indice WHERE clave=?", (clave,))
    return _fila_a_info(filas[0]) if filas else None

def registrar_pendiente(ruta, motivo, hash_hex=None):
    """Modo 'solo informar': anota el hallazgo sin mover el archivo."""
    ruta = os.path.abspath(ruta)
    with _LOCK:
        # un pendiente se puede volver a detectar: sin sincronizacion estricta
        _escribir("INSERT OR REPLACE INTO indice (clave, estado, origen, motivo, hash, fecha) VALUES (?, ?, ?, ?, ?, ?)",
                  ("pend:" + ruta, "pendiente", ruta, motivo, hash_hex, datetime.now().strftime("%Y-%m-%d %H:%M")),
                  durable=False)

def reconciliar_indice():
    """Repara el indice: quita pendientes y cuarentenas cuyo archivo ya no existe, y
    recupera archivos que estan en la carpeta de cuarentena pero se perdieron del indice."""
    with _LOCK:
        con = _conectar()
        try:
            with con:
                for clave, estado, origen in con.execute("SELECT clave, estado, origen FROM indice").fetchall():
                    if estado == "pendiente":
                        if not os.path.exists(origen or ""):
                            con.execute("DELETE FROM indice WHERE clave=?", (clave,))
                    elif not os.path.exists(os.path.join(CARPETA_CUARENTENA, clave)):
                        con.execute("DELETE FROM indice WHERE clave=?", (clave,))
                try:
                    nombres = os.listdir(CARPETA_CUARENTENA)
                except Exception:
                    nombres = []
                conocidos = {f[0] for f in con.execute("SELECT clave FROM indice")}
                for nombre in nombres:
                    if nombre.endswith(".mt_cuarentena") and nombre not in conocidos:
                        original = re.sub(r"(\.\d+)?\.mt_cuarentena$", "", nombre)
                        con.execute("INSERT OR IGNORE INTO indice (clave, estado, origen, motivo, hash, fecha) "
                                    "VALUES (?, ?, ?, ?, ?, ?)",
                                    (nombre, "cuarentena", os.path.join(CARPETA_RECUPERADOS, original),
                                     "Recuperado: se perdio su registro de origen", None,
                                     datetime.now().strftime("%Y-%m-%d %H:%M")))
        finally:
            con.close()

def enviar_cuarentena(ruta_origen, motivo="", hash_hex=None):
    if es_ruta_sistema(ruta_origen):
        raise PermissionError("Es un archivo del sistema: SEMAVIR no lo mueve.")
    with _LOCK:
        ruta_origen = os.path.abspath(ruta_origen)
        base = os.path.basename(ruta_origen)
        nombre_nuevo = base + ".mt_cuarentena"
        contador = 1
        while os.path.exists(os.path.join(CARPETA_CUARENTENA, nombre_nuevo)):
            nombre_nuevo = "%s.%d.mt_cuarentena" % (base, contador)
            contador += 1
        ruta_destino = os.path.join(CARPETA_CUARENTENA, nombre_nuevo)
        shutil.move(ruta_origen, ruta_destino)
        try:
            os.chmod(ruta_destino, 0o600)  # sin permiso de ejecucion
        except Exception:
            pass
        con = _conectar()
        try:
            with con:   # las dos escrituras van juntas: o se hacen las dos o ninguna
                con.execute("DELETE FROM indice WHERE clave=?", ("pend:" + ruta_origen,))
                con.execute("INSERT OR REPLACE INTO indice (clave, estado, origen, motivo, hash, fecha) "
                            "VALUES (?, ?, ?, ?, ?, ?)",
                            (nombre_nuevo, "cuarentena", ruta_origen, motivo, hash_hex,
                             datetime.now().strftime("%Y-%m-%d %H:%M")))
        finally:
            con.close()
        return nombre_nuevo

def marcar_seguro(clave):
    """Marca como seguro: si estaba en cuarentena lo devuelve a su lugar, y en ambos
    casos recuerda su hash para no volver a marcarlo.
    Devuelve (ruta_final, recordado). recordado es False si el archivo es demasiado grande."""
    with _LOCK:
        info = obtener_item(clave)
        if not info:
            raise FileNotFoundError("El elemento ya no esta en la lista.")
        if (info.get("estado") or "cuarentena") == "cuarentena":
            ruta_actual = os.path.join(CARPETA_CUARENTENA, clave)
            if not os.path.exists(ruta_actual):
                raise FileNotFoundError("El archivo no esta en cuarentena.")
            destino = info["origen"]
            os.makedirs(os.path.dirname(destino), exist_ok=True)
            if os.path.exists(destino):
                destino = destino + ".restaurado"
            shutil.move(ruta_actual, destino)
        else:
            destino = info["origen"]
            if not os.path.exists(destino):
                raise FileNotFoundError("El archivo ya no existe.")
        hash_hex = info.get("hash") or hash_archivo(destino)
        if hash_hex:
            agregar_lista_blanca(hash_hex, destino)
        _escribir("DELETE FROM indice WHERE clave=?", (clave,))
        return destino, bool(hash_hex)

def triturar_archivo(nombre, pasadas=3):
    """Destruye un archivo que YA esta en cuarentena (por pedazos, sin llenar la RAM)."""
    if nombre.startswith("pend:"):
        raise ValueError("Primero envia el archivo a cuarentena.")
    ruta = os.path.realpath(os.path.join(CARPETA_CUARENTENA, nombre))
    carpeta = os.path.realpath(CARPETA_CUARENTENA)
    if os.path.dirname(ruta) != carpeta or os.path.islink(os.path.join(CARPETA_CUARENTENA, nombre)):
        raise ValueError("Solo se pueden triturar archivos que esten en cuarentena.")
    tamanio = os.path.getsize(ruta)
    bloque = 64 * 1024
    with open(ruta, "rb+") as f:
        for _ in range(pasadas):
            f.seek(0)
            restante = tamanio
            while restante > 0:
                n = min(bloque, restante)
                f.write(os.urandom(n))
                restante -= n
            f.flush()
            os.fsync(f.fileno())
    os.remove(ruta)
    with _LOCK:
        _escribir("DELETE FROM indice WHERE clave=?", (nombre,))

# --------------------------
# AUDITORIA DE PUNTOS DE ARRANQUE
# No recorre el disco: mira solo los lugares donde un malware se instala para volver a
# ejecutarse en cada inicio. Son pocos archivos chicos, asi que tarda una fraccion de segundo.
# Solo informa: NUNCA mueve nada (un .bashrc o un crontab no se pueden mandar a cuarentena).
# --------------------------
PATRON_RC_SHELL = re.compile(
    r"((curl|wget)[^\n]*\|\s*(sudo\s+)?(ba|z)?sh\b|base64\s+(-d|--decode)|\bnc\s+-|/dev/tcp/"
    r"|\b(nohup|setsid|exec|source|bash|sh|python3?|perl)\s+[^\n]*(/tmp/|/var/tmp/|/dev/shm/))",
    re.IGNORECASE)
PATRON_ARRANQUE_WIN = re.compile(
    r"(\\temp\\|\\users\\public\\|powershell[^\n]*\s-(e|enc|encodedcommand)\b|\bmshta\b|\bwscript\b|\bcscript\b"
    r"|regsvr32[^\n]*/i:http|certutil[^\n]*-urlcache|base64)",
    re.IGNORECASE)
EXT_EJECUTABLES_WIN = (".exe", ".scr", ".pif", ".com")
EXT_SCRIPTS_WIN = (".bat", ".cmd", ".vbs", ".vbe", ".js", ".jse", ".wsf", ".ps1")
ARCHIVOS_RC = (".bashrc", ".bash_profile", ".bash_login", ".profile", ".bash_aliases",
               ".zshrc", ".zprofile", ".xprofile", ".xsessionrc")

def _lineas_arranque(texto, tipo):
    """Lineas sospechosas de un archivo de arranque: [(numero, linea, motivo)]."""
    hallazgos = []
    for numero, linea in enumerate(texto.splitlines(), 1):
        l = linea.strip()
        if not l or l.startswith("#"):
            continue
        if tipo == "systemd" and not l.startswith("Exec"):
            continue
        if tipo == "cron" and re.match(r"^[A-Za-z_][A-Za-z0-9_]*\s*=", l):
            continue   # variables de entorno de crontab (PATH=..., MAILTO=...)
        motivo = None
        for rx, m in GRAVES_COMPILADOS:
            if rx.search(l):
                motivo = "Patron grave: " + m
                break
        if not motivo:
            if tipo == "shell" and PATRON_RC_SHELL.search(l):
                motivo = "Ejecuta algo oculto o desde una carpeta temporal"
            elif tipo in ("cron", "systemd") and PATRON_LANZADOR.search(l):
                motivo = "Ejecuta algo oculto o desde una carpeta temporal"
            elif tipo == "windows" and PATRON_ARRANQUE_WIN.search(l):
                motivo = "Ejecuta algo oculto o desde una carpeta temporal"
        if motivo:
            hallazgos.append((numero, l[:90], motivo))
    return hallazgos

def _leer_texto_corto(ruta):
    try:
        with open(ruta, "rb") as f:
            return f.read(TAM_MAX_ARRANQUE).decode("utf-8", errors="ignore")
    except Exception:
        return None

def auditar_arranque():
    """Devuelve (revisados, hallazgos). revisados: lista de lugares mirados.
    hallazgos: lista de (origen, motivo)."""
    revisados = []
    hallazgos = []
    home = os.path.expanduser("~")

    def revisar(ruta, tipo, descripcion=None):
        texto = _leer_texto_corto(ruta)
        if texto is None:
            return
        revisados.append(descripcion or ruta)
        if tipo == "desktop":
            motivo = analizar_lanzador(texto)
            if motivo:
                hallazgos.append((ruta, motivo))
            return
        for numero, linea, motivo in _lineas_arranque(texto, tipo):
            hallazgos.append(("%s (linea %d)" % (ruta, numero), "%s: %s" % (motivo, linea)))

    def listar(carpeta, terminaciones):
        try:
            return [os.path.join(carpeta, n) for n in sorted(os.listdir(carpeta)) if n.lower().endswith(terminaciones)]
        except OSError:
            return []

    if os.name != "nt":
        for ruta in listar(os.path.join(home, ".config", "autostart"), (".desktop",)):
            revisar(ruta, "desktop")
        for nombre in ARCHIVOS_RC:
            ruta = os.path.join(home, nombre)
            if os.path.isfile(ruta):
                revisar(ruta, "shell")
        for ruta in listar(os.path.join(home, ".config", "systemd", "user"), (".service",)):
            revisar(ruta, "systemd")
        try:
            r = subprocess.run(["crontab", "-l"], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=5)
            if r.returncode == 0:
                revisados.append("crontab del usuario")
                texto = r.stdout[:TAM_MAX_ARRANQUE].decode("utf-8", errors="ignore")
                for numero, linea, motivo in _lineas_arranque(texto, "cron"):
                    hallazgos.append(("crontab del usuario (linea %d)" % numero, "%s: %s" % (motivo, linea)))
        except (OSError, subprocess.SubprocessError):
            pass
        # Del sistema: solo se leen
        if os.path.isfile("/etc/crontab"):
            revisar("/etc/crontab", "cron")
        for ruta in listar("/etc/cron.d", ("",)):
            if os.path.isfile(ruta):
                revisar(ruta, "cron")
        if os.path.isfile("/etc/rc.local"):
            revisar("/etc/rc.local", "shell")
    else:
        carpetas = []
        appdata = os.environ.get("APPDATA")
        if appdata:
            carpetas.append(os.path.join(appdata, "Microsoft", "Windows", "Start Menu", "Programs", "Startup"))
        programdata = os.environ.get("PROGRAMDATA")
        if programdata:
            carpetas.append(os.path.join(programdata, "Microsoft", "Windows", "Start Menu", "Programs", "StartUp"))
        for carpeta in carpetas:
            for ruta in listar(carpeta, EXT_SCRIPTS_WIN + EXT_EJECUTABLES_WIN + (".lnk",)):
                if ruta.lower().endswith(EXT_EJECUTABLES_WIN):
                    revisados.append(ruta)
                    hallazgos.append((ruta, "Programa ejecutable puesto directamente en la carpeta Inicio"))
                elif ruta.lower().endswith(EXT_SCRIPTS_WIN):
                    revisar(ruta, "windows")
                else:
                    revisados.append(ruta)
        try:
            import winreg
            claves = (r"Software\Microsoft\Windows\CurrentVersion\Run",
                      r"Software\Microsoft\Windows\CurrentVersion\RunOnce")
            for raiz, nombre_raiz in ((winreg.HKEY_CURRENT_USER, "HKCU"), (winreg.HKEY_LOCAL_MACHINE, "HKLM")):
                for subclave in claves:
                    try:
                        abierta = winreg.OpenKey(raiz, subclave)
                    except OSError:
                        continue
                    try:
                        i = 0
                        while True:
                            try:
                                nombre, valor, _ = winreg.EnumValue(abierta, i)
                            except OSError:
                                break
                            i += 1
                            origen = "%s\\%s [%s]" % (nombre_raiz, subclave, nombre)
                            revisados.append(origen)
                            valor = str(valor)
                            if PATRON_ARRANQUE_WIN.search(valor) or any(rx.search(valor) for rx, _m in GRAVES_COMPILADOS):
                                hallazgos.append((origen, "Arranque sospechoso: " + valor[:90]))
                    finally:
                        winreg.CloseKey(abierta)
        except ImportError:
            pass
        except Exception:
            pass
    return revisados, hallazgos

# --------------------------
# ESCANEO Y VIGILANCIA (corren en hilos, hablan con la ventana por una cola)
# --------------------------
def rutas_propias():
    propias = {os.path.realpath(os.path.abspath(__file__)), os.path.realpath(ARCHIVO_BASE),
               os.path.realpath(ARCHIVO_LISTA_BLANCA), os.path.realpath(ARCHIVO_HASHES_MALOS),
               os.path.realpath(ARCHIVO_PAQUETES), os.path.realpath(ARCHIVO_DB)}
    for sufijo in ("-wal", "-shm", "-journal", ".corrupto"):
        propias.add(os.path.realpath(ARCHIVO_DB + sufijo))
    return propias

def carpeta_permitida(real):
    norm = os.path.normcase(os.path.normpath(real))
    return norm not in CARPETAS_PROHIBIDAS

def procesar_ruta(ruta, modo_auto, hashes_malos, paquetes=None):
    """Escanea un archivo y registra el hallazgo. Devuelve (estado, motivo) o None."""
    motivo, hash_hex = escanear_archivo(ruta, hashes_malos, paquetes)
    if not motivo:
        return None
    try:
        if modo_auto:
            try:
                enviar_cuarentena(ruta, motivo, hash_hex)
                return ("cuarentena", motivo)
            except PermissionError:
                motivo = motivo + " [ruta del sistema: no se mueve]"
        registrar_pendiente(ruta, motivo, hash_hex)
        return ("pendiente", motivo)
    except FileNotFoundError:
        return None  # otro hilo ya lo movio, o el archivo desaparecio
    except Exception as e:
        return ("error", "No se pudo procesar " + ruta + ": " + str(e))

def _recorrer(carpeta, errores=None):
    """Genera las rutas de archivos de la carpeta, salteando los de SEMAVIR y los enlaces.
    Usa os.scandir (una consulta al sistema por entrada) en vez de resolver cada ruta."""
    base = os.path.realpath(carpeta)
    excluidas = {os.path.realpath(CARPETA_CUARENTENA), os.path.realpath(CARPETA_REGISTROS)}
    propias = rutas_propias()
    pendientes = [base]
    while pendientes:
        actual = pendientes.pop()
        try:
            with os.scandir(actual) as it:
                entradas = list(it)
        except OSError as e:
            if errores is not None:
                errores.append(e)
            continue
        for entrada in entradas:
            try:
                if entrada.is_symlink():
                    continue
                ruta = entrada.path
                if entrada.is_dir(follow_symlinks=False):
                    if ruta not in excluidas:
                        pendientes.append(ruta)
                elif entrada.is_file(follow_symlinks=False):
                    if ruta not in propias:
                        yield ruta
            except OSError:
                continue

def escanear_carpeta(carpeta, modo_auto, detener, cola):
    revisados = 0
    hallados = 0
    relajados = 0
    sin_acceso = 0
    errores_dir = []
    hashes_malos = None
    try:
        sincronizar_hashes_txt()
        hashes_malos = BaseHashes()
        paquetes = cargar_paquetes_confiables()
        # Primero se cuentan los archivos, para poder mostrar el avance real.
        total = 0
        for _ in _recorrer(carpeta):
            if detener.is_set():
                break
            total += 1
        cola.put(("total", total))
        for ruta in _recorrer(carpeta, errores_dir):
            if detener.is_set():
                break
            if not os.access(ruta, os.R_OK):
                sin_acceso += 1
                continue
            revisados += 1
            if contexto_confiable(ruta, paquetes):
                relajados += 1
            resultado = procesar_ruta(ruta, modo_auto, hashes_malos, paquetes)
            if resultado:
                if resultado[0] == "error":
                    cola.put(("log", resultado[1]))
                else:
                    hallados += 1
                    cola.put(("hallazgo", ruta, resultado[1], resultado[0]))
            if revisados % 25 == 0:
                cola.put(("progreso", revisados))
        if not detener.is_set() and revisados % 25 != 0:
            cola.put(("progreso", revisados))
    except Exception as e:
        cola.put(("log", "Error durante el escaneo: " + str(e)))
    finally:
        if hashes_malos is not None:
            hashes_malos.cerrar()
    cola.put(("fin", revisados, hallados, detener.is_set(), relajados, sin_acceso + len(errores_dir)))

def instantanea(carpeta):
    foto = {}
    for ruta in _recorrer(carpeta):
        try:
            st = os.stat(ruta)
            foto[ruta] = (st.st_mtime, st.st_size)
        except Exception:
            pass
    return foto

def vigilar_carpeta(carpeta, modo_auto_fn, detener, cola, intervalo=INTERVALO_VIGILANCIA):
    """Revisa cada tanto solo los archivos nuevos o modificados."""
    previa = instantanea(carpeta)
    cola.put(("log", "Vigilancia activa en: %s (%d archivos de referencia, revision cada %d s)." % (
        carpeta, len(previa), intervalo)))
    while not detener.wait(intervalo):
        try:
            actual = instantanea(carpeta)
            cambiados = [r for r, firma in actual.items() if previa.get(r) != firma]
            if cambiados:
                sincronizar_hashes_txt()
                hashes_malos = BaseHashes()
                try:
                    paquetes = cargar_paquetes_confiables()
                    for ruta in cambiados:
                        if detener.is_set():
                            break
                        resultado = procesar_ruta(ruta, modo_auto_fn(), hashes_malos, paquetes)
                        if resultado and resultado[0] != "error":
                            cola.put(("hallazgo", ruta, resultado[1], resultado[0]))
                finally:
                    hashes_malos.cerrar()
            previa = actual
        except Exception as e:
            cola.put(("log", "Error en la vigilancia (sigue activa): " + str(e)))
    cola.put(("log", "Vigilancia detenida."))

# --------------------------
# REPORTE
# --------------------------
def generar_reporte(resultados):
    ahora = datetime.now()
    ruta = os.path.join(CARPETA_REGISTROS, "reporte_" + ahora.strftime("%Y%m%d_%H%M%S") + ".txt")
    lineas = [APP_NOMBRE + " - Reporte", "Fecha: " + ahora.strftime("%Y-%m-%d %H:%M:%S"), "",
              "Hallazgos de esta sesion: %d" % len(resultados)]
    for fecha, ruta_arch, motivo, estado in resultados:
        lineas.append("  [%s] %s  %s\n      Motivo: %s" % (estado.upper(), fecha, ruta_arch, motivo))
    lineas += ["", "Estado actual de la lista:"]
    indice = cargar_indice()
    if not indice:
        lineas.append("  (vacia)")
    for clave, info in indice.items():
        lineas.append("  [%s] %s\n      Motivo: %s\n      Fecha: %s" % (
            info.get("estado", "cuarentena").upper(), info.get("origen", "?"),
            info.get("motivo", ""), info.get("fecha", "")))
    with open(ruta, "w", encoding="utf-8") as f:
        f.write("\n".join(lineas) + "\n")
    return ruta

# --------------------------
# BARRA DE PROGRESO CONTINUA (franja verde solida, sin bloques)
# Mientras se cuentan los archivos, un tramo verde se desliza de izquierda
# a derecha. Ya conocido el total, la franja crece continua hasta el borde;
# al completarse tapa toda la casilla de verde, de extremo a extremo.
# --------------------------
class BarraProgreso:
    def __init__(self, master, ancho=150):
        self.ancho = ancho
        self.alto = 14
        self.canvas = tk.Canvas(master, width=ancho, height=self.alto, bg=FONDO_LISTA,
                                relief="sunken", bd=1, highlightthickness=0)
        self.modo = "quieta"
        self.fraccion = 0.0
        self.pos = 0.0
        self._animando = False

    def pack(self, **opciones):
        self.canvas.pack(**opciones)

    def _x_ini(self):
        return 1.5

    def _x_fin(self):
        return self.ancho - 1.5

    def reiniciar(self):
        self.modo = "quieta"
        self.fraccion = 0.0
        self.canvas.delete("all")

    def iniciar(self):
        """Animacion de espera mientras se cuentan los archivos."""
        self.modo = "espera"
        self.pos = 0.0
        if not self._animando:
            self._paso()

    def fijar(self, fraccion):
        self.modo = "carga"
        self.fraccion = min(1.0, max(0.0, fraccion))
        self._dibujar()

    def terminar(self, completo):
        self.modo = "carga"
        if completo:
            self.fraccion = 1.0
        self._dibujar()
        self.canvas.update_idletasks()

    def _dibujar(self):
        self.canvas.delete("all")
        if self.fraccion <= 0.0:
            return
        x1 = self._x_ini()
        x2 = self._x_ini() + self.fraccion * (self._x_fin() - self._x_ini())
        self.canvas.create_rectangle(x1, 1.5, x2, self.alto - 1.5,
                                     fill=COLOR_PROGRESO, outline=COLOR_PROGRESO)

    def _paso(self):
        if self.modo != "espera":
            self._animando = False
            return
        self._animando = True
        self.canvas.delete("all")
        ancho_tramo = max(22.0, self.ancho * 0.35)
        recorrido = (self._x_fin() - self._x_ini()) - ancho_tramo
        self.pos = (self.pos + 7.0) % (recorrido + 14.0)
        avance = max(0.0, self.pos - 7.0)
        x1 = self._x_ini() + avance
        x2 = min(self._x_fin(), x1 + ancho_tramo)
        self.canvas.create_rectangle(x1, 1.5, x2, self.alto - 1.5,
                                     fill=COLOR_PROGRESO, outline=COLOR_PROGRESO)
        self.canvas.after(90, self._paso)

# --------------------------
# INTERFAZ GRAFICA - WINDOWS CLASICO
# --------------------------
class SemavirApp:
    def __init__(self, root):
        self.root = root
        self.root.title(APP_NOMBRE + " | Microtechnology")
        self.root.geometry("640x520")
        self.root.minsize(620, 460)
        self.root.configure(bg=FONDO_VENTANA)
        self.root.protocol("WM_DELETE_WINDOW", self.cerrar)

        self.en_escaneo = False
        self.vigilando = False
        self.modo_auto = False
        self.detener_evento = threading.Event()
        self.detener_vigilancia = threading.Event()
        self.cola = queue.Queue()
        self.claves_lista = []
        self.resultados = []
        self.total_archivos = 0
        self.var_auto = tk.BooleanVar(value=False)

        self.crear_menu()

        titulo = tk.Label(root, text=APP_NOMBRE, font=("Arial", 22, "bold"), bg=FONDO_VENTANA, fg=BARRA_TITULO)
        titulo.pack(pady=(6, 4))

        # Lo de abajo se empaqueta primero para que nunca quede cortado en pantallas chicas.
        marco_botones = tk.Frame(root, bg=FONDO_VENTANA)
        marco_botones.pack(side="bottom", pady=8)

        self.btn_escanear = self.boton(marco_botones, "Iniciar Escaneo", self.iniciar_escaneo)
        self.btn_detener = self.boton(marco_botones, "Detener", self.detener_escaneo)
        self.btn_seguro = self.boton(marco_botones, "Marcar como Seguro", self.accion_seguro)
        self.btn_triturar = self.boton(marco_botones, "Triturar Definitivo", self.accion_triturar)

        self.btn_escanear.grid(row=0, column=0, padx=5)
        self.btn_detener.grid(row=0, column=1, padx=5)
        self.btn_seguro.grid(row=0, column=2, padx=5)
        self.btn_triturar.grid(row=0, column=3, padx=5)

        # Barra de estado clasica: detalle del elemento elegido, progreso y contador.
        marco_estado = tk.Frame(root, bg=FONDO_VENTANA, relief="sunken", bd=2)
        marco_estado.pack(side="bottom", fill="x", padx=15)
        self.lbl_detalle = tk.Label(marco_estado, text="Listo.", bg=FONDO_VENTANA, fg=TEXTO,
                                    font=FUENTE, anchor="w")
        self.lbl_detalle.pack(side="left", fill="x", expand=True)
        self.lbl_contador = tk.Label(marco_estado, text="Revisados: 0", bg=FONDO_VENTANA, fg=TEXTO, font=FUENTE)
        self.lbl_contador.pack(side="right", padx=4)
        self.barra = BarraProgreso(marco_estado, ancho=150)
        self.barra.pack(side="right", padx=4)

        marco_lista = tk.Frame(root, bg=FONDO_VENTANA)
        marco_lista.pack(side="bottom", padx=15, pady=5, fill="x")
        barra_lista = tk.Scrollbar(marco_lista)
        barra_lista.pack(side="right", fill="y")
        self.lista_cuarentena = tk.Listbox(marco_lista, height=5, bg=FONDO_LISTA, fg=TEXTO, relief="sunken",
                                           bd=2, font=FUENTE, yscrollcommand=barra_lista.set)
        self.lista_cuarentena.pack(side="left", fill="x", expand=True)
        barra_lista.config(command=self.lista_cuarentena.yview)
        self.lista_cuarentena.bind("<<ListboxSelect>>", self.mostrar_detalle)
        self.lista_cuarentena.bind("<Double-Button-1>", self.ver_detalle_completo)

        marco_registro = tk.Frame(root, bg=FONDO_VENTANA)
        marco_registro.pack(padx=15, pady=5, fill="both", expand=True)
        barra_reg = tk.Scrollbar(marco_registro)
        barra_reg.pack(side="right", fill="y")
        self.caja_registro = tk.Text(marco_registro, height=8, bg=FONDO_LISTA, fg=TEXTO, relief="sunken",
                                     bd=2, font=FUENTE, wrap="word", yscrollcommand=barra_reg.set)
        self.caja_registro.pack(side="left", fill="both", expand=True)
        barra_reg.config(command=self.caja_registro.yview)

        self.refrescar_lista()
        self.log(APP_NOMBRE + " iniciado — Microtechnology Software. Pulsa 'Iniciar Escaneo' y elegi la carpeta a revisar.")
        for aviso in AVISOS_INICIO:
            self.log(aviso)
        self.root.after(150, self.procesar_cola)

    # ---------- menu (las funciones extra viven aca para no llenar la ventana de botones) ----------
    def crear_menu(self):
        def nuevo_menu(padre):
            return tk.Menu(padre, tearoff=0, bg=FONDO_VENTANA, fg=TEXTO, activebackground=BARRA_TITULO,
                           activeforeground=RESALTE, font=FUENTE)

        barra = nuevo_menu(self.root)
        m_archivo = nuevo_menu(barra)
        m_archivo.add_command(label="Exportar reporte", command=self.exportar_reporte)
        m_archivo.add_separator()
        m_archivo.add_command(label="Salir", command=self.cerrar)

        m_prot = nuevo_menu(barra)
        m_prot.add_command(label="Enviar a cuarentena", command=self.accion_cuarentena)
        m_prot.add_command(label="Vigilar carpeta...", command=self.alternar_vigilancia)
        self.indice_menu_vigilar = m_prot.index("end")
        m_prot.add_command(label="Auditar puntos de arranque", command=self.auditar_arranque_ui)
        m_prot.add_separator()
        m_prot.add_checkbutton(label="Mover a cuarentena automaticamente", variable=self.var_auto,
                               command=self.cambiar_modo, selectcolor=FONDO_LISTA)
        self.menu_proteccion = m_prot

        m_conf = nuevo_menu(barra)
        m_conf.add_command(label="Editar frases...", command=self.editar_frases)
        m_conf.add_command(label="Paquetes confiables...", command=self.editar_paquetes)
        m_conf.add_command(label="Lista blanca...", command=self.ver_lista_blanca)
        m_conf.add_command(label="Importar lista de hashes...", command=self.importar_hashes_ui)
        m_conf.add_command(label="Estado de la base de datos...", command=self.ver_estado_db)

        barra.add_cascade(label="Archivo", menu=m_archivo)
        barra.add_cascade(label="Proteccion", menu=m_prot)
        barra.add_cascade(label="Configuracion", menu=m_conf)
        self.root.config(menu=barra)

    # ---------- construccion ----------
    def boton(self, master, texto, comando):
        return tk.Button(master, text=texto, command=comando, bg=FONDO_VENTANA, fg=TEXTO,
                         activebackground=SOMBRA_CLARA, relief="raised", bd=2, padx=8, pady=2, font=FUENTE)

    # ---------- registro y lista ----------
    def log(self, mensaje):
        self.caja_registro.insert(tk.END, mensaje + "\n")
        self.caja_registro.see(tk.END)
        try:
            lineas = int(str(self.caja_registro.index("end-1c")).split(".")[0])
            if lineas > MAX_LINEAS_REGISTRO:
                self.caja_registro.delete("1.0", "%d.0" % (lineas - MAX_LINEAS_REGISTRO))
        except Exception:
            pass
        escribir_historial(mensaje)

    def refrescar_lista(self):
        reconciliar_indice()
        self.lista_cuarentena.delete(0, tk.END)
        self.claves_lista = []
        for clave, info in cargar_indice().items():
            if info.get("estado", "cuarentena") == "pendiente":
                texto = "[PENDIENTE]  " + info.get("origen", "?")
            else:
                texto = "[CUARENTENA]  " + clave + "  <-  " + info.get("origen", "?")
            self.lista_cuarentena.insert(tk.END, texto)
            self.claves_lista.append(clave)
        self.lbl_detalle.config(text="Listo.")

    def clave_seleccionada(self):
        sel = self.lista_cuarentena.curselection()
        if not sel:
            messagebox.showinfo("SEMAVIR", "Primero elegi un elemento de la lista.")
            return None
        return self.claves_lista[sel[0]]

    def mostrar_detalle(self, evento=None):
        sel = self.lista_cuarentena.curselection()
        if not sel:
            return
        info = obtener_item(self.claves_lista[sel[0]]) or {}
        linea = "[%s] %s" % (info.get("estado", "cuarentena").upper(), info.get("motivo", "(sin datos)"))
        self.lbl_detalle.config(text=linea[:85])

    def ver_detalle_completo(self, evento=None):
        sel = self.lista_cuarentena.curselection()
        if not sel:
            return
        info = obtener_item(self.claves_lista[sel[0]]) or {}
        messagebox.showinfo("SEMAVIR - Detalle", "Estado: %s\nFecha: %s\nMotivo: %s\nOrigen: %s" % (
            info.get("estado", "cuarentena").upper(), info.get("fecha", ""),
            info.get("motivo", "(sin datos)"), info.get("origen", "?")))

    def cambiar_modo(self):
        self.modo_auto = bool(self.var_auto.get())
        self.log("Modo: " + ("mover a cuarentena automaticamente." if self.modo_auto
                             else "solo informar (los archivos no se mueven)."))

    # ---------- escaneo ----------
    def elegir_carpeta(self, titulo, inicial):
        carpeta = filedialog.askdirectory(title=titulo, initialdir=inicial)
        if not carpeta:
            return None
        real = os.path.realpath(carpeta)
        if not carpeta_permitida(real):
            messagebox.showwarning("SEMAVIR", "Por seguridad no se revisan carpetas del sistema ni /home completo. Elegi una carpeta tuya.")
            return None
        return real

    def iniciar_escaneo(self):
        if self.en_escaneo:
            return
        real = self.elegir_carpeta("Elegi la carpeta a escanear", os.path.expanduser("~"))
        if not real:
            return
        self.en_escaneo = True
        self.detener_evento = threading.Event()
        self.btn_escanear.config(state="disabled")
        self.total_archivos = 0
        self.barra.reiniciar()
        self.barra.iniciar()
        self.lbl_contador.config(text="Contando archivos...")
        self.log("Escaneo iniciado en: " + real + (" (modo automatico)" if self.modo_auto else " (solo informar)"))
        hilo = threading.Thread(target=escanear_carpeta,
                                args=(real, self.modo_auto, self.detener_evento, self.cola), daemon=True)
        hilo.start()

    def detener_escaneo(self):
        if self.en_escaneo:
            self.detener_evento.set()
            self.log("Deteniendo escaneo...")
        else:
            self.log("No hay ningun escaneo en curso.")

    def procesar_cola(self):
        refrescar = False
        try:
            for _ in range(MSGS_POR_TICK):
                msg = self.cola.get_nowait()
                if msg[0] == "log":
                    self.log(msg[1])
                elif msg[0] == "total":
                    self.total_archivos = msg[1]
                    self.barra.fijar(0.0)
                    self.lbl_contador.config(text="Revisados: 0 de %d" % msg[1])
                elif msg[0] == "progreso":
                    total = max(self.total_archivos, 1)
                    self.barra.fijar(msg[1] / float(total))
                    self.lbl_contador.config(text="Revisados: %d de %d (%d%%)" % (
                        msg[1], self.total_archivos, min(100, msg[1] * 100 // total)))
                elif msg[0] == "hallazgo":
                    _, ruta, motivo, estado = msg
                    self.resultados.append((datetime.now().strftime("%H:%M:%S"), ruta, motivo, estado))
                    etiqueta = "EN CUARENTENA" if estado == "cuarentena" else "SOSPECHOSO (sin mover)"
                    self.log(etiqueta + ": " + ruta + "\n    Motivo: " + motivo)
                    refrescar = True   # la lista se actualiza una sola vez al final de la tanda
                elif msg[0] == "fin":
                    _, revisados, hallados, interrumpido, relajados, sin_acceso = msg
                    self.en_escaneo = False
                    self.barra.terminar(not interrumpido)
                    self.btn_escanear.config(state="normal")
                    if interrumpido:
                        self.lbl_contador.config(text="Detenido: %d de %d archivos" % (revisados, self.total_archivos))
                    else:
                        self.lbl_contador.config(text="Completado: %d de %d archivos (100%%)" % (revisados, self.total_archivos))
                    estado = "interrumpido" if interrumpido else "terminado"
                    self.log("Escaneo %s. Revisados: %d. Hallazgos: %d. Paquetes confiables (reglas relajadas): %d. Sin acceso: %d." % (
                        estado, revisados, hallados, relajados, sin_acceso))
        except queue.Empty:
            pass
        except Exception as e:
            self.log("Error interno al actualizar la ventana: " + str(e))
        if refrescar:
            try:
                self.refrescar_lista()
            except Exception as e:
                self.log("No se pudo actualizar la lista: " + str(e))
        self.root.after(150 if self.cola.empty() else 20, self.procesar_cola)

    # ---------- vigilancia ----------
    def alternar_vigilancia(self):
        if self.vigilando:
            self.detener_vigilancia.set()
            self.vigilando = False
            self.menu_proteccion.entryconfig(self.indice_menu_vigilar, label="Vigilar carpeta...")
            self.log("Vigilancia detenida por el usuario.")
            return
        inicial = "/media/" + os.environ.get("USER", "")
        if not os.path.isdir(inicial):
            inicial = os.path.expanduser("~")
        real = self.elegir_carpeta("Carpeta a vigilar (para pendrives: /media/tu_usuario)", inicial)
        if not real:
            return
        self.vigilando = True
        self.detener_vigilancia = threading.Event()
        self.menu_proteccion.entryconfig(self.indice_menu_vigilar, label="Dejar de vigilar")
        hilo = threading.Thread(target=vigilar_carpeta,
                                args=(real, lambda: self.modo_auto, self.detener_vigilancia, self.cola),
                                daemon=True)
        hilo.start()

    # ---------- acciones sobre la lista ----------
    def accion_seguro(self):
        clave = self.clave_seleccionada()
        if not clave:
            return
        if not messagebox.askyesno("SEMAVIR", "Marcar como seguro hace que SEMAVIR ignore este archivo "
                                   "(mientras no cambie su contenido).\nSi estaba en cuarentena, se devuelve a su lugar.\n\n¿Continuar?"):
            return
        try:
            destino, recordado = marcar_seguro(clave)
            if recordado:
                self.log("Marcado como seguro (no se volvera a marcar mientras no cambie): " + destino)
            else:
                self.log("Restaurado en: " + destino + ". Es muy grande para recordarlo: puede volver a marcarse.")
        except Exception as e:
            self.log("No se pudo marcar como seguro: " + str(e))
        self.refrescar_lista()

    def accion_cuarentena(self):
        clave = self.clave_seleccionada()
        if not clave:
            return
        info = obtener_item(clave) or {}
        if info.get("estado", "cuarentena") != "pendiente":
            self.log("Ese archivo ya esta en cuarentena.")
            return
        try:
            enviar_cuarentena(info["origen"], info.get("motivo", ""), info.get("hash"))
            self.log("Enviado a cuarentena: " + info["origen"])
        except Exception as e:
            self.log("No se pudo enviar a cuarentena: " + str(e))
        self.refrescar_lista()

    def accion_triturar(self):
        clave = self.clave_seleccionada()
        if not clave:
            return
        if clave.startswith("pend:"):
            info = obtener_item(clave) or {}
            if not messagebox.askyesno("SEMAVIR", "Ese archivo todavia esta en su lugar original.\n"
                                       "Se movera a cuarentena y se destruira. Es IRREVERSIBLE.\n¿Continuar?"):
                return
            try:
                clave = enviar_cuarentena(info["origen"], info.get("motivo", ""), info.get("hash"))
            except Exception as e:
                self.log("No se pudo enviar a cuarentena: " + str(e))
                self.refrescar_lista()
                return
        elif not messagebox.askyesno("SEMAVIR", "Triturar '" + clave + "' es IRREVERSIBLE.\n¿Seguro que queres destruirlo?"):
            return
        try:
            triturar_archivo(clave)
            self.log("Archivo triturado definitivamente: " + clave)
        except Exception as e:
            self.log("No se pudo triturar: " + str(e))
        self.refrescar_lista()

    # ---------- dialogos ----------
    def nueva_ventana(self, titulo):
        ventana = tk.Toplevel(self.root)
        ventana.title(titulo)
        ventana.configure(bg=FONDO_VENTANA)
        return ventana

    def dialogo_texto(self, titulo, instruccion, inicial, al_guardar):
        ventana = self.nueva_ventana(titulo)
        tk.Label(ventana, text=instruccion, bg=FONDO_VENTANA, fg=TEXTO, font=FUENTE,
                 justify="left").pack(padx=10, pady=(10, 4))
        caja = tk.Text(ventana, height=18, width=70, bg=FONDO_LISTA, fg=TEXTO, relief="sunken", bd=2, font=FUENTE)
        caja.pack(padx=10, pady=4)
        caja.insert("1.0", inicial)

        def aceptar():
            if al_guardar(caja.get("1.0", "end-1c")):
                ventana.destroy()

        self.boton(ventana, "Guardar", aceptar).pack(pady=8)

    def editar_frases(self):
        def guardar(texto):
            nueva, errores = parsear_frases(texto)
            if errores:
                messagebox.showwarning("SEMAVIR", "\n".join(errores[:8]))
                return False
            if not nueva:
                messagebox.showwarning("SEMAVIR", "La lista no puede quedar vacia.")
                return False
            base_intenciones.clear()
            base_intenciones.update(nueva)
            guardar_json(ARCHIVO_BASE, base_intenciones)
            self.log("Frases guardadas: %d en %d categorias." % (sum(len(v) for v in nueva.values()), len(nueva)))
            return True

        self.dialogo_texto("Editar frases sospechosas",
                           "Una frase por linea, con el formato:  categoria | frase",
                           frases_a_texto(base_intenciones), guardar)

    def editar_paquetes(self):
        def guardar(texto):
            try:
                guardar_paquetes(texto)
            except Exception as e:
                messagebox.showwarning("SEMAVIR", "No se pudo guardar: " + str(e))
                return False
            self.log("Paquetes confiables actualizados.")
            return True

        self.dialogo_texto("Paquetes confiables",
                           "Un nombre de paquete por linea (ademas de los que ya trae SEMAVIR).\n"
                           "Solo valen dentro de carpetas site-packages o dist-packages.",
                           paquetes_a_texto(), guardar)

    def ver_lista_blanca(self):
        ventana = self.nueva_ventana("Lista blanca (archivos marcados como seguros)")
        entradas = list(cargar_lista_blanca().items())
        lista = tk.Listbox(ventana, width=80, height=14, bg=FONDO_LISTA, fg=TEXTO, relief="sunken", bd=2, font=FUENTE)
        lista.pack(padx=10, pady=10)
        for _, info in entradas:
            lista.insert(tk.END, info.get("ruta", "?") + "   (" + info.get("fecha", "") + ")")

        def quitar():
            sel = lista.curselection()
            if not sel:
                messagebox.showinfo("SEMAVIR", "Primero elegi un elemento de la lista.")
                return
            hash_hex, info = entradas[sel[0]]
            quitar_lista_blanca(hash_hex)
            self.log("Quitado de la lista blanca: " + info.get("ruta", "?"))
            lista.delete(sel[0])
            del entradas[sel[0]]

        self.boton(ventana, "Quitar de la lista blanca", quitar).pack(pady=(0, 10))

    def importar_hashes_ui(self):
        ruta = filedialog.askopenfilename(title="Elegi la lista de hashes SHA-256 (txt o csv)",
                                          initialdir=os.path.expanduser("~"))
        if not ruta:
            return
        try:
            nuevos, total = importar_hashes(ruta)
            self.log("Lista de hashes actualizada: %d nuevos, %d en total." % (nuevos, total))
            if total >= MAX_HASHES:
                self.log("Se alcanzo el limite de %d hashes: los que faltaban no se agregaron." % MAX_HASHES)
        except Exception as e:
            self.log("No se pudo importar la lista: " + str(e))

    # ---------- auditoria de arranque y estado de la base (v7) ----------
    def auditar_arranque_ui(self):
        self.root.config(cursor="watch")
        self.root.update_idletasks()
        try:
            revisados, hallazgos = auditar_arranque()
        except Exception as e:
            self.log("No se pudo auditar el arranque: " + str(e))
            return
        finally:
            self.root.config(cursor="")
        self.log("Auditoria de arranque: %d puntos revisados, %d sospechosos." % (len(revisados), len(hallazgos)))
        hora = datetime.now().strftime("%H:%M:%S")
        for origen, motivo in hallazgos:
            self.log("ARRANQUE SOSPECHOSO: " + origen + "\n    Motivo: " + motivo)
            self.resultados.append((hora, origen, motivo, "arranque"))
        ventana = self.nueva_ventana("Auditoria de puntos de arranque")
        if hallazgos:
            tk.Label(ventana, text="Se encontraron %d entradas sospechosas en %d puntos revisados.\n"
                     "SEMAVIR no las toca: revisalas a mano." % (len(hallazgos), len(revisados)),
                     bg=FONDO_VENTANA, fg=TEXTO, font=FUENTE, justify="left").pack(padx=10, pady=(10, 4))
            lista = tk.Listbox(ventana, width=90, height=12, bg=FONDO_LISTA, fg=TEXTO, relief="sunken", bd=2, font=FUENTE)
            lista.pack(padx=10, pady=4)
            for origen, motivo in hallazgos:
                lista.insert(tk.END, origen + "  ->  " + motivo)
        else:
            tk.Label(ventana, text="Todo en orden: se revisaron %d puntos de arranque\ny no se encontro nada sospechoso." % len(revisados),
                     bg=FONDO_VENTANA, fg=TEXTO, font=FUENTE).pack(padx=20, pady=20)
        self.boton(ventana, "Cerrar", ventana.destroy).pack(pady=8)

    def ver_estado_db(self):
        try:
            e = estadisticas_db()
        except Exception as ex:
            messagebox.showwarning("SEMAVIR", "No se pudo leer la base de datos: " + str(ex))
            return
        messagebox.showinfo("SEMAVIR - Base de datos",
                            "Archivo: %s\nTamano: %.1f MB\n\nHashes de malware: %d\nLista blanca: %d\n"
                            "En cuarentena: %d\nPendientes: %d" % (
                                ARCHIVO_DB, e["tamanio"] / 1048576.0, e["hashes"], e["lista_blanca"],
                                e["cuarentena"], e["pendientes"]))

    # ---------- reporte ----------
    def exportar_reporte(self):
        try:
            ruta = generar_reporte(self.resultados)
            self.log("Reporte guardado en: " + ruta)
        except Exception as e:
            self.log("No se pudo guardar el reporte: " + str(e))

    def cerrar(self):
        self.detener_evento.set()
        self.detener_vigilancia.set()
        self.root.destroy()

if __name__ == "__main__":
    raiz = tk.Tk()
    app = SemavirApp(raiz)
    raiz.mainloop()
