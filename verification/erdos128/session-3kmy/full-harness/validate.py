"""Immutable request, exact partition and dependency guards for the Fin10 donor gate."""
import hashlib
import json
from pathlib import Path
import re

KIND = "E128_FIN10_DONOR_SUPPORT"
SCOPE = "fin10_donor_and_support_closure_3kmy"
SESSION = "sess-20261214-0602-3kmy"
PREFIX = "verification/erdos128/session-3kmy/"
HARNESS = PREFIX + "full-harness/"
WORKFLOW = ".github/workflows/erdos128-fin10-full-session-3kmy.yml"
BRANCH = "swarm/problem-Erdos128.erdos_128"
REPOSITORY = "tharunekam/math-work"
WORKERS = tuple(f"s{i:02d}" for i in range(16))
COMMON = ("Interpolation", "Midpoint", "TenPacket", "TenMeaning", "TenCover",
          "TenSymmetry", "TenSigned", "TenCones")
SUPPORT = ("W160Mask", "SupportLift", "TenSupportHom", "TenSupportTable",
           "Fin10Support3kmy", "SupportContracts3kmy")
EXCEPTIONAL = ("MeshFifteen", "CoversUnion", "FifteenAssembly")
MATHLIB_IMPORTS = {"Mathlib", "Mathlib.Analysis.Convex.StdSimplex", "Mathlib.Analysis.Convex.Topology"}
TOTAL_MODULES = 2248
FINAL_COMPILES = 103
AXIOM_TARGETS = (
    "W160ConcreteFan.heavy_mesh", "W160ConcreteFan.sparse_of_cells",
    "GeometryContracts3kmy.rows_identity", "GeometryContracts3kmy.neighbors_identity",
    "GeometryContracts3kmy.heavy_mesh_literal", "GeometryContracts3kmy.certificate_meaning",
    "GeometryContracts3kmy.sparse_of_cells_literal", "W160MeshFifteen.signs", "W160MeshFifteen.excludes",
    "W160CoversUnion.closed_covers", "W160CoversUnion.closed_union", "W160CoversUnion.boundary",
    "W160FifteenAssembly.good_of_991", "W160FifteenAssembly.sparse_of_991",
    "W160OriginalEvidence.ten_class_sparse_half", "E128Session3kmy.ten_class_target",
    "E128Session3kmy.mask_of_ten_class_support", "E128SupportExpected3kmy.graph_exact_type",
    "E128SupportExpected3kmy.ten_vertex_exact_type", "E128SupportExpected3kmy.supported_sixteen_exact_type",
    "E128SupportExpected3kmy.vega_graph_exact_type", "E128SupportExpected3kmy.choose_exact_type",
    "E128SupportExpected3kmy.ordered_energy_exact_type", "E128SupportExpected3kmy.supported_sixteen_literal_type",
)
CONTRACT = "GeometryContracts3kmy"
FILES = ("common.py", "prepare.py", "pins.json", "reuse_common.py", "reuse_ordinary.py",
         "split-19.json.gz", "assignments.json", "validate.py", "freeze.py", "bind.py",
         "run.py", "bundle.py", "artifacts.py", "join.py")
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
DECL = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
HEX40 = re.compile(r"[a-f0-9]{40}")
HEX64 = re.compile(r"[a-f0-9]{64}")
PLAN_SHA = "167c4c63b7debd6da3d5cd2f24447f8c1d5f4f0565310eeb73a2c3692b2f1bf3"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def byte_binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def canonical_digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def check_binding(value):
    require(isinstance(value, dict) and type(value.get("bytes")) is int and value["bytes"] >= 0
            and bool(HEX64.fullmatch(value.get("sha256", "")))
            and bool(HEX40.fullmatch(value.get("git_blob", ""))), "Invalid complete byte binding")


def safe_path(value):
    require(isinstance(value, str) and value and "\\" not in value and "\x00" not in value
            and "\n" not in value and ":" not in value, "Invalid relative path")
    path = Path(value)
    require(not path.is_absolute() and all(p not in ("", ".", "..") for p in path.parts)
            and path.as_posix() == value, "Escaping or noncanonical relative path")
    return path


def source_path(value):
    safe_path(value)
    require(value.startswith(("lemmas/E128Session3kmy/Geometry/", "lemmas/E128Session3kmy/Support/",
                              "lemmas/E128Session3kmy/Exceptional/", "lemmas/E128Session3kmy/Deferred/",
                              "lemmas/E128Session3kmy/Aggregate/", PREFIX)),
            "Source leaves the owned Fin10 packet")
    return value


def lean_code(text):
    """Blank nested comments and strings; this lexical guard is not a Lean parser."""
    chars, i, n = list(text), 0, len(text)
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
            require(depth == 0, "Unclosed Lean comment")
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
    forbidden = r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b|#\s*eval\b"
    commands = r"(?m)^\s*(?:elab|macro|syntax|initialize|builtin_initialize|run_elab)\b"
    require(not re.search(forbidden, code) and not re.search(commands, code),
            "Forbidden proof placeholder, axiom or executable extension: " + label)
    return code


def source_imports(text, label):
    code = source_tokens(text, label)
    imports = []
    for line in code.splitlines():
        match = re.fullmatch(r"\s*(?:public\s+)?import\s+(.+?)\s*", line)
        if match:
            for module in match.group(1).split():
                require(bool(DECL.fullmatch(module)), "Invalid import in " + label)
                imports.append(module)
    return imports


def validate_request(request):
    require(request.get("schema_version") == 1 and request.get("kind") == KIND
            and request.get("repair_scope") == SCOPE and request.get("session_id") == SESSION,
            "Wrong donor request schema, scope or session")
    require(all(HEX40.fullmatch(request.get(k, "")) for k in ("source_commit", "source_tree")),
            "Missing immutable source commit/tree")
    require(request.get("registered_stock_verdict") is None, "No registered stock verdict is asserted")
    require(request.get("repository") == REPOSITORY and request.get("workflow") == WORKFLOW,
            "Wrong repository or workflow")
    require(set(request.get("harness_files", {})) == set(FILES), "Every executable control must be frozen")
    for value in request["harness_files"].values():
        check_binding(value)
    require(request["pins"] == request["harness_files"]["pins.json"], "Pinned runtime control binding")
    require(request["source_plan_sha256"] == PLAN_SHA, "Original numerical plan must remain fixed")
    require(isinstance(request.get("common_reuse"), dict) and isinstance(request.get("ordinary_reuse"), dict),
            "Explicit fixed historical provenance is required")
    common, geometry, support = request["common_sources"], request["geometry"], request["support"]
    require([m["module"] for m in common] == list(COMMON), "Exact common-eight source order")
    require(len(geometry) == 49, "Exactly 49 fresh geometry modules")
    require([m["module"] for m in support] == list(SUPPORT), "Exact six Support modules")
    require([m["module"] for m in request["exceptional"]] == list(EXCEPTIONAL), "Exact three exceptional modules")
    require(request["geometry_contract"]["module"] == CONTRACT, "Independent geometry literal contract")
    entries = common + geometry + support + request["exceptional"] + [request["geometry_contract"]]
    names = [e["module"] for e in entries]
    require(len(names) == len(set(names)) == 67, "Disjoint geometry/common/exceptional/Support source names")
    for entry in entries + request.get("overrides", []):
        require(bool(NAME.fullmatch(entry.get("module", ""))), "Invalid proof module name")
        source_path(entry["path"])
        check_binding(entry)
        require(isinstance(entry.get("imports"), list) and all(DECL.fullmatch(n) for n in entry["imports"]),
                "Frozen import map required for every owned source")
    for entry in request["data"]:
        source_path(entry["path"])
        check_binding(entry)
    require(len({e["path"] for e in request["data"]}) == len(request["data"]), "Duplicate frozen input")
    require([w["id"] for w in request["workers"]] == list(WORKERS), "Exactly sixteen ordered workers")
    for worker in request["workers"]:
        for key in ("numerical", "deferred"):
            require(isinstance(worker[key], list) and all(NAME.fullmatch(m) for m in worker[key]),
                    "Invalid worker assignment")
    targets = request["theorems"]
    require(targets == list(AXIOM_TARGETS) and len(targets) == len(set(targets)) == 24,
            "All twenty-four literal/exceptional/endpoint axiom targets must be explicit")
    require("W160OriginalEvidence.ten_class_sparse_half" in targets
            and "E128SupportExpected3kmy.supported_sixteen_literal_type" in targets,
            "Closed donor and literal sixteen-vertex endpoint are required")
    for key in ("compile_timeout_seconds", "kernel_timeout_seconds"):
        require(type(request[key]) is int and 1 <= request[key] <= 3600, "Bounded per-command timeout")
    require(request.get("mathlib_modules") == ["Mathlib"], "Genuine full Mathlib closure required")


def validate_partitions(request, plan, imports):
    shared = list(plan["shared"])
    numerical = [m for shard in plan["shards"] for m in shard]
    numerical += [n.removesuffix(".olean") for n in plan["archived"] if n.endswith(".olean")]
    deferred, aggregate = list(plan["remaining"]), list(plan["aggregate"])
    require(shared == list(COMMON) and len(numerical) == 1890 and len(deferred) == 247 and len(aggregate) == 44,
            "Exact original source partitions")
    require(len(set(shared + numerical + deferred + aggregate)) == 2189
            and set(shared + numerical + deferred + aggregate) == set(plan["sources"]) == set(imports),
            "Disjoint complete original source coverage")
    numerical_assigned = [m for w in request["workers"] for m in w["numerical"]]
    deferred_assigned = [m for w in request["workers"] for m in w["deferred"]]
    require(len(numerical_assigned) == len(set(numerical_assigned)) == 1890
            and set(numerical_assigned) == set(numerical), "Numerical checks must cover every object exactly once")
    require(len(deferred_assigned) == len(set(deferred_assigned)) == 247
            and set(deferred_assigned) == set(deferred), "Deferred compiles must cover every source exactly once")
    override_names = [e["module"] for e in request.get("overrides", [])]
    require(len(override_names) == len(set(override_names))
            and set(override_names) <= set(deferred + aggregate), "Only freshly compiled deferred/aggregate sources may change")
    actual_imports = dict(imports)
    actual_imports.update({e["module"]: e["imports"] for e in request.get("overrides", [])})
    available = set(shared + numerical) | MATHLIB_IMPORTS
    for worker in request["workers"]:
        require(worker["deferred"] == [m for m in deferred if m in set(worker["deferred"])],
                "Original deferred topological order must be preserved")
        seen = set(available)
        for module in worker["deferred"]:
            require(set(actual_imports[module]) <= seen, "Cross-worker or missing deferred dependency: " + module)
            seen.add(module)
    seen = set(shared) | MATHLIB_IMPORTS
    for entry in request["geometry"] + [request["geometry_contract"]] + request["exceptional"]:
        require(entry["module"] not in plan["sources"] and set(entry["imports"]) <= seen,
                "Geometry collision or non-topological dependency: " + entry["module"])
        seen.add(entry["module"])
    seen.update(numerical + deferred)
    require(aggregate[-1] == "OriginalTenClass" and aggregate[0] == "FinalLinks", "Original final assembly order")
    for module in aggregate:
        require(set(actual_imports[module]) <= seen, "Missing aggregate dependency: " + module)
        seen.add(module)
    for entry in request["support"]:
        require(entry["module"] not in seen and set(entry["imports"]) <= seen,
                "Support collision or missing dependency: " + entry["module"])
        seen.add(entry["module"])
    require(len(seen - MATHLIB_IMPORTS) == TOTAL_MODULES, "Complete donor/Support closure must contain 2248 modules")
    return {"shared": shared, "numerical": numerical, "deferred": deferred, "aggregate": aggregate}
