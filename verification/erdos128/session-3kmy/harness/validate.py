"""Scope and source guards for the first Fin10 geometry replay."""
import hashlib
from pathlib import Path
import re

KIND = "E128_FIN10_GEOMETRY"
SCOPE = "fin10_geometry_closure_3kmy"
SESSION = "sess-20261214-0602-3kmy"
CONTRACT = "GeometryContracts3kmy"
PREFIX = "verification/erdos128/session-3kmy/"
HARNESS = PREFIX + "harness/"
HARNESS_FILES = (
    "common.py", "prepare.py", "run.py", "validate.py",
    "bind.py", "freeze.py", "pins.json", "reuse_common.py",
)
COMMON_MODULES = ("Interpolation", "Midpoint", "TenPacket", "TenMeaning",
                  "TenCones", "TenSigned", "TenSymmetry", "TenCover")
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
HEX40 = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")


def byte_binding(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def source_path(value):
    if not isinstance(value, str):
        raise ValueError("Source path must be text")
    path = Path(value)
    if path.is_absolute() or ".." in path.parts or ":" in value or "\n" in value:
        raise ValueError("Invalid source path")
    if not value.startswith(("lemmas/E128Session3kmy/Geometry/", PREFIX)):
        raise ValueError("Source path leaves the owned packet")
    return value


def check_binding(value):
    if (not isinstance(value, dict) or type(value.get("bytes")) is not int
            or value["bytes"] < 0 or not HEX40.fullmatch(value.get("git_blob", ""))
            or not HEX64.fullmatch(value.get("sha256", ""))):
        raise ValueError("Invalid byte binding")


def lean_code(text):
    """Blank nested comments and strings without changing line boundaries."""
    chars = list(text)
    i, n = 0, len(text)
    while i < n:
        if text.startswith("--", i):
            end = text.find("\n", i)
            end = n if end == -1 else end
            chars[i:end] = " " * (end - i)
            i = end
        elif text.startswith("/-", i):
            begin, depth = i, 1
            i += 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                raise ValueError("Unclosed Lean block comment")
            chars[begin:i] = ["\n" if c == "\n" else " " for c in text[begin:i]]
        elif text[i] == '"':
            begin = i
            i += 1
            while i < n:
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            else:
                raise ValueError("Unclosed Lean string")
            chars[begin:i] = ["\n" if c == "\n" else " " for c in text[begin:i]]
        else:
            i += 1
    return "".join(chars)


def source_tokens(text, label):
    code = lean_code(text)
    if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|#\s*eval\b", code):
        raise ValueError("Forbidden proof placeholder, axiom or executable construct: " + label)
    return code


def validate_request(request):
    if (request.get("schema_version") != 1 or request.get("kind") != KIND
            or request.get("repair_scope") != SCOPE or request.get("session_id") != SESSION):
        raise ValueError("Wrong request schema, scope or session")
    for key in ("source_commit", "source_tree"):
        if not HEX40.fullmatch(request.get(key, "")):
            raise ValueError("Missing immutable " + key)
    if request.get("registered_stock_verdict") is not None:
        raise ValueError("This support replay cannot assert a stock verdict")
    check_binding(request.get("pins"))
    hashes = request.get("harness_files")
    if not isinstance(hashes, dict) or set(hashes) != set(HARNESS_FILES):
        raise ValueError("Every executable harness file must be frozen")
    for value in hashes.values():
        check_binding(value)
    modules = request.get("modules")
    if not isinstance(modules, list) or len(modules) != 57:
        raise ValueError("This bounded geometry closure requires exactly 57 proof source modules")
    names = []
    paths = []
    for entry in modules:
        module = entry.get("module", "")
        if not NAME.fullmatch(module) or module in names or module == CONTRACT:
            raise ValueError("Invalid or duplicate proof module")
        names.append(module)
        paths.append(source_path(entry["path"]))
        check_binding(entry)
    if not set(COMMON_MODULES) <= set(names):
        raise ValueError("All eight unchanged historical common sources are required")
    if not isinstance(request.get("common_reuse"), dict) or not request["common_reuse"]:
        raise ValueError("Exact common artifact provenance is required")
    if set(request.get("imported_modules", [])) != set(COMMON_MODULES):
        raise ValueError("Imported-module manifest must name exactly the original common eight")
    if request.get("compiled_modules") != [name for name in names if name not in COMMON_MODULES]:
        raise ValueError("Strict-compile order does not match the remaining 49 source modules")
    if len(set(paths)) != len(paths):
        raise ValueError("Duplicate proof source path")
    contract = request.get("contract", {})
    if contract.get("module") != CONTRACT or not isinstance(contract.get("content"), str):
        raise ValueError("Independent GeometryContracts3kmy source is required")
    check_binding(contract)
    if byte_binding(contract["content"].encode("utf-8")) != {
            key: contract[key] for key in ("bytes", "sha256", "git_blob")}:
        raise ValueError("Literal independent contract binding mismatch")
    source_path(contract["path"])
    for entry in request.get("data", []):
        source_path(entry["path"])
        check_binding(entry)
    targets = request.get("theorems")
    if (not isinstance(targets, list) or not targets or len(targets) != len(set(targets))
            or any(not isinstance(name, str) or not NAME.fullmatch(name) for name in targets)):
        raise ValueError("Nonempty unique named axiom coverage is required")
    if not any(name.startswith(CONTRACT + ".") for name in targets):
        raise ValueError("The independent literal guard needs named axiom coverage")
    for key in ("compile_timeout_seconds", "kernel_timeout_seconds"):
        if type(request.get(key)) is not int or not 1 <= request[key] <= 1800:
            raise ValueError("This gate preserves the original 1800-second command bounds")
    if request.get("mathlib_modules") != ["Mathlib"]:
        raise ValueError("Original broad Mathlib imports require the genuine full Mathlib cache")
