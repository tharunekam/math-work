"""Small explicit request schema shared by the freezer and strict replay driver."""
import hashlib
import json
from pathlib import Path
import re

from common import binding
from contracts import MODULE, NAME, endpoint_contract

HERE = Path(__file__).resolve().parent
OWNED = ("lemmas/E128Session46fb/", "verification/erdos128/session-46fb/")
ORIGINAL_COMMIT = "cab699ae1168696a0bef6ff3be234429737df6b2"
HEX40 = re.compile(r"[0-9a-f]{40}")


def byte_binding(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def safe_path(path):
    if not isinstance(path, str) or not path or Path(path).is_absolute() or ":" in path or "\n" in path:
        raise ValueError("Unsafe repository path")
    if any(p in {".", "..", ""} for p in path.split("/")):
        raise ValueError("Noncanonical repository path")
    return path


def strip_comments(text):
    """Preserve newlines while removing ordinary and nested Lean comments."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif text.startswith("-/", i):
                depth, i = depth - 1, i + 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            # Keep strings intact. A suspected forbidden construct inside a
            # string is conservatively rejected rather than executing metacode.
            out.append(text[i])
            i += 1
            while i < len(text):
                out.append(text[i])
                if text[i] == "\\" and i + 1 < len(text):
                    out.append(text[i + 1])
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise ValueError("Unterminated Lean comment")
    return "".join(out)


def source_gate(data, available, label):
    text = strip_comments(data.decode("utf-8"))
    forbidden = r"\b(?:sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|initialize|builtin_initialize|run_tac|run_elab|elab|elab_rules|macro|macro_rules|syntax|notation|infix|infixl|infixr|prefix|postfix|declare_syntax_cat|proof_wanted|ofReduceBool|ofReduceNat)\b|#\s*(?:eval|run)\b"
    if re.search(forbidden, text):
        raise ValueError("Unapproved proof/metaprogram construct in " + label)
    for option, value in re.findall(r"\bset_option\s+([A-Za-z0-9_.]+)\s+(\S+)", text):
        if option in {"autoImplicit", "relaxedAutoImplicit"} and value == "false":
            continue
        if option not in {"maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats"}:
            raise ValueError("Unapproved option override in " + label + ": " + option)
    for imported in re.findall(r"(?m)^\s*import\s+([^\s]+)", text):
        if imported not in available and imported != "Mathlib" and not imported.startswith("Mathlib."):
            raise ValueError("Import is not an earlier exact module or pinned Mathlib: " + imported)


def originals():
    rows = json.loads((HERE / "originals.json").read_bytes())["originals"]
    if [r["module"] for r in rows] != ["Interpolation", "W160Mask", "SupportLift", "VegaDonors"]:
        raise ValueError("Wrong original dependency order")
    if any(r["original_commit"] != ORIGINAL_COMMIT for r in rows):
        raise ValueError("Original inputs are not the cab699 interface")
    if rows[-1]["git_blob"] != "09eecfbe966f786dd49c29057168c73f3664c122":
        raise ValueError("Original VegaDonors blob mismatch")
    return rows


COMPACT14_PROFILE = "compact14_1a4f_054d3f13"
COMPACT14_SHA256 = "2750addac7103ad171bfd0e92d3a8071122b17e216fc1be6037cf0ac1cbb4618"


def borrowed_dependencies(spec):
    """Only the reviewed immutable six-module Compact14 closure is borrowable."""
    profile = spec.get("dependency_profile")
    if profile is None:
        if "dependency_profile" in spec:
            raise ValueError("Explicit dependency profile must be recognized")
        return [], []
    if profile != COMPACT14_PROFILE:
        raise ValueError("Unknown dependency profile")
    raw = (HERE / "compact14.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != COMPACT14_SHA256:
        raise ValueError("Reviewed Compact14 dependency allowlist changed")
    pinned = json.loads(raw)
    return pinned["modules"], pinned["theorems"]


def build_contract(spec, support_content=None):
    mode = spec["mode"]
    imports = spec.get("contract_imports") or [spec["modules"][-1]["module"]]
    if mode == "full_d2_endpoint":
        donor = spec["donor_theorem"]
        transfer = spec.get("transfer_theorem")
        if donor not in spec["theorems"] or (transfer and transfer not in spec["theorems"]):
            raise ValueError("Endpoint theorem omitted from named axiom coverage")
        content, names = endpoint_contract(imports, donor, transfer, spec.get("transfer_selector", "explicit_rows"))
    elif mode == "support_lemma":
        if support_content is None:
            raise ValueError("Support request needs an independently written contract")
        content = support_content
        names = spec["contract_theorems"]
        if not names or any(not n.startswith(MODULE + ".") or not NAME.fullmatch(n) for n in names):
            raise ValueError("Invalid support contract named theorem coverage")
    else:
        raise ValueError("Unknown scope; no threshold weakening is implicit")
    return {"module": MODULE, "content": content, "theorems": names, **byte_binding(content.encode())}


def validate_request(request):
    if (request.get("schema_version"), request.get("kind")) != (1, "E128_D2_46FB"):
        raise ValueError("Wrong frozen request schema or ownership scope")
    for key in ("source_commit", "source_tree"):
        if not isinstance(request.get(key), str) or not HEX40.fullmatch(request[key]):
            raise ValueError("An immutable commit/tree is required")
    if request["pins"] != binding(HERE / "pins.json"):
        raise ValueError("Runtime pins differ from the reviewed harness")
    if request["original_inputs"] != binding(HERE / "originals.json"):
        raise ValueError("Original source bindings differ from the reviewed harness")
    spec = request["spec"]
    modules = request["modules"]
    borrowed, borrowed_theorems = borrowed_dependencies(spec)
    if borrowed:
        if request.get("dependency_profile") != spec["dependency_profile"]:
            raise ValueError("Frozen dependency profile differs from specification")
        if request.get("borrowed_theorems") != borrowed_theorems:
            raise ValueError("Borrowed theorem audit coverage changed")
        if request.get("compact14_inputs") != binding(HERE / "compact14.json"):
            raise ValueError("Compact14 allowlist binding differs from reviewed harness")
    elif any(k in request for k in ("dependency_profile", "borrowed_theorems", "compact14_inputs")):
        raise ValueError("Borrowed dependency fields require the exact reviewed profile")
    fixed = originals() + borrowed
    count = len(fixed)
    if not count < len(modules) <= 4096 or modules[:count] != fixed:
        raise ValueError("Missing immutable dependencies or invalid source count")
    if [(m["module"], m["path"]) for m in modules[count:]] != [(m["module"], m["path"]) for m in spec["modules"]]:
        raise ValueError("Frozen module list differs from the committed specification")
    names = [m["module"] for m in modules]
    paths = [m["path"] for m in modules]
    if len(names) != len(set(names)) or len(paths) != len(set(paths)):
        raise ValueError("Duplicate source module or path")
    for entry in modules[count:]:
        if not NAME.fullmatch(entry["module"]) or not entry["module"].startswith("E128Session46fb."):
            raise ValueError("Generated modules must be in the owned namespace")
        if safe_path(entry["path"]) != "lemmas/" + entry["module"].replace(".", "/") + ".lean":
            raise ValueError("Module/path mismatch")
    all_data = request.get("data", [])
    for entry in all_data:
        if not safe_path(entry["path"]).startswith(OWNED):
            raise ValueError("Data is outside this session's packet")
    if len({m["path"] for m in all_data}) != len(all_data):
        raise ValueError("Duplicate data path")
    if not request["theorems"] or request["theorems"] != spec["theorems"]:
        raise ValueError("Missing or inconsistent named theorem coverage")
    if len(set(request["theorems"])) != len(request["theorems"]):
        raise ValueError("Repeated axiom target")
    for name in request["theorems"]:
        if not NAME.fullmatch(name) or not name.startswith("E128Session46fb."):
            raise ValueError("Axiom target must be a session theorem")
    contract = request["contract"]
    fresh = build_contract(spec, contract["content"] if spec["mode"] == "support_lemma" else None)
    if fresh != contract:
        raise ValueError("Independent contract does not match its exact specification")
    source_gate(contract["content"].encode(), set(names), "independent contract")
    bounds = {"compile_timeout_seconds": (1, 1800), "kernel_timeout_seconds": (1, 1800),
              "total_timeout_seconds": (60, 14400)}
    for key, (low, high) in bounds.items():
        if type(request.get(key)) is not int or not low <= request[key] <= high:
            raise ValueError("Out-of-range bounded verification timeout: " + key)
    if request.get("registered_stock_verdict") is not None:
        raise ValueError("A modular support check is not an upstream stock verdict")

