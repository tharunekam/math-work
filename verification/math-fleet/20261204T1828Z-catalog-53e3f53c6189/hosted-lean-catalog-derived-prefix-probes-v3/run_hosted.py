#!/usr/bin/env python3
"""Pinned conditional Lean helper verification; never an official target verdict.

Only prepare/postcheck/receipt run on the host. compile runs in the network-disabled,
read-only-input container created by run_hosted.sh. No official checker source
is modified or invoked. The canonical admitted statement supplies definitions;
every helper theorem must have a complete permitted-axiom report.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone, timedelta
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import time

PINS = {
    "canonical_commit": "45583739b5a48476aafa12295eb4ffdca4394523",
    "formal_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "manifest_sha256": "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9",
    "lean_toolchain": "leanprover/lean4:v4.33.1",
    "lean_commit": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
    "statement_blob": "8e6f47db25dce111b34a67c5e5c0c7e474202d37",
    "statement_sha256": "25bfbaabd622fca54b35b71a17311b81a8c59ce21db9e8dc1223b03ecd8c99f5",
    "source_commit": "d29d7f9d190fbd19a99c676c38194ee0cb184cfe",
    "tools_tree": "bd31ae738464861deea081256c62177c3d90223c",
    "data_tree": "aec07a153dc3cad64bddac60b64af57a3fb79aff",
    "lean_archive_sha256": "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235",
}
MODULE_HASHES = {
    "CatalogRupCore": "db29a5f0c8e10a3c101cb788fa34e486505ef219640289b35d0fb615dbce7862",
    "CatalogRup35Review": "2fcfe5d94731846c07e1166517f31db0d562f4ea0cd829674ac3deb7e1dcc771",
    "Geometry35": "9a16f0da93d20fb2c068d88391e34da84ddad9b6040b1166c40b8cfdb44d915e",
    "Sinz35": "e2bad8430e94ca0ff43cb8656fd384008f06f50d5462449e9e219cfd99aa3ba4",
    "Encoding35": "8d9eb7354e12068395c51555c70e260463224f36507d3bd782bcdcc6c8df58d8",
    "Component35Review": "332d4c30af70bec1c18f8376c62ddf1fc79b20e7ea0917b5ff40ed604a5bee78",
    "Projection35Review": "cd5cb1695f6f7ac3990be65e1f4298451e73d0fbe77dc2931b6eb52ad30e9bf8",
    "RegionEncoding35Review": "927944cad349fca9f288c81cb36f640753caac4643d0c6f199754afcfa1fa791",
    "ConcreteCatalog35Review": "8705d5abad67593147198062226e8e70af445e9288d49b9aeb27714f11483a28",
    "CornerIncidenceReview": "7e0c58444267951f685d6ef0c58946078cb9296bfec4874a487254b293c2c7b4",
    "CatalogInput35": "e0a2c8e838c5dbe0f8969b43fcfbacda72c4aee4f8b974ab11912599461e3b6f",
    "CornerPrefixRowReview": "cc163a0718c202966f9d5f83f8c1072db8bae14c71effcda3eb16ad9e8bb70b1",
    "CornerSlotDecodeReview": "4f972d832847f5ee3ecd3f519e4b147f3b96c91fb79e9fd26cf85bf70e6e1b78",
    "CornerFastIncidenceReview": "06f54624c175dee8e86efa8714bbe6a756293fcd1cdb1058c88f6a5aac958616",
    "CornerClauseWitnessReview": "86ed09a995f4aa3f32485e074da8326288dcfa586c9188d59395d64d97547b97",
    "CornerDerivedPrefixReview": "258190c1df277d7bc5d64815f91cbfc8b8969c454d5c67dc3118bec0ad989787",
    "CornerDerivedPrefixCoverProbeReview": "17697992bc92f80e64ebf423f6d1ffbef785cc7faa64262c819c5fecab34e561",
    "CornerDerivedPrefixInteriorProbeReview": "498167caa81ac2a15bbe1933441daac164f01f4feb52248b3dd7b8fed0bd218d",
    "CornerDerivedPrefixExteriorProbeReview": "86885fd260d109941e35b1903b59f4122d4e5099488f6dccd9c06c26a7140379"
}
MODULES = list(MODULE_HASHES)
MODULE_IMPORTS = {
    "CatalogRupCore": [
        "Std.Sat.CNF",
        "Mathlib.Data.Nat.Bitwise"
    ],
    "CatalogRup35Review": [
        "CatalogRupCore"
    ],
    "Geometry35": [
        "OMAStatements.S_oeis_a214294"
    ],
    "Sinz35": [
        "Geometry35"
    ],
    "Encoding35": [
        "Sinz35"
    ],
    "Component35Review": [
        "Mathlib"
    ],
    "Projection35Review": [
        "Geometry35",
        "Component35Review"
    ],
    "RegionEncoding35Review": [
        "Projection35Review",
        "Encoding35"
    ],
    "ConcreteCatalog35Review": [
        "RegionEncoding35Review"
    ],
    "CornerIncidenceReview": [
        "RegionEncoding35Review",
        "ConcreteCatalog35Review"
    ],
    "CatalogInput35": [
        "CatalogRup35Review"
    ],
    "CornerPrefixRowReview": [
        "CornerIncidenceReview",
        "CatalogRup35Review"
    ],
    "CornerSlotDecodeReview": [
        "Lean.Elab.Tactic.Omega",
        "Mathlib.Tactic.SplitIfs"
    ],
    "CornerFastIncidenceReview": [
        "CornerPrefixRowReview",
        "CornerSlotDecodeReview"
    ],
    "CornerClauseWitnessReview": [
        "CornerFastIncidenceReview"
    ],
    "CornerDerivedPrefixReview": [
        "CornerClauseWitnessReview",
        "CatalogInput35"
    ],
    "CornerDerivedPrefixCoverProbeReview": [
        "CornerDerivedPrefixReview"
    ],
    "CornerDerivedPrefixInteriorProbeReview": [
        "CornerDerivedPrefixReview"
    ],
    "CornerDerivedPrefixExteriorProbeReview": [
        "CornerDerivedPrefixReview"
    ]
}
ORIGINAL_MODULES = ["Geometry35", "Sinz35", "Encoding35"]
PACKET_KIND = "hosted_northwest_clause_derived_prefix_probes"
PACKET_REVISION = 3
THEOREM_COUNT = 116
NEW_THEOREM_COUNT = 8
DEPENDENCY_THEOREM_COUNT = 108
ORIGINAL_PREFIX = "research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/lean-audit/derived/"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKENS = {
    "sorry", "admit", "native_decide", "axiom", "constant", "unsafe",
    "extern", "implemented_by", "run_elab", "run_meta", "debug.skipKernelTC",
}
STATEMENT = "statements/oeis-a214294.lean"
STAGED = "OMAStatements/S_oeis_a214294.lean"
STATEMENT_MODULE = "OMAStatements.S_oeis_a214294"
CHECKER_FILES = ["tools/check.sh", "tools/lint.py", "tools/oma_stage.lean", "tools/oma_audit.lean"]
MODULE_SECONDS = {
    "CatalogRupCore": 180,
    "CatalogRup35Review": 180,
    "Geometry35": 180,
    "Sinz35": 180,
    "Encoding35": 180,
    "Component35Review": 180,
    "Projection35Review": 180,
    "RegionEncoding35Review": 180,
    "ConcreteCatalog35Review": 180,
    "CornerIncidenceReview": 240,
    "CatalogInput35": 180,
    "CornerPrefixRowReview": 180,
    "CornerSlotDecodeReview": 180,
    "CornerFastIncidenceReview": 180,
    "CornerClauseWitnessReview": 180,
    "CornerDerivedPrefixReview": 180,
    "CornerDerivedPrefixCoverProbeReview": 180,
    "CornerDerivedPrefixInteriorProbeReview": 180,
    "CornerDerivedPrefixExteriorProbeReview": 180
}
AUDIT_SECONDS = 180
COMPILE_SECONDS = 1500
RESERVE_BYTES = 512 * 1024 * 1024
MEMORY_GUARD_MODE = "cgroup_v2_memory_current_bytes"
CHARGED_MEMORY_ABORT_KIB = 5900000
CHARGED_MEMORY_ABORT_BYTES = CHARGED_MEMORY_ABORT_KIB * 1024
EXPECTED_CGROUP_MEMORY_MAX_BYTES = 6 * 1024 * 1024 * 1024
CGROUP_ROOT = Path("/sys/fs/cgroup")
PROC_SELF_CGROUP = Path("/proc/self/cgroup")
PROC_SELF_MOUNTINFO = Path("/proc/self/mountinfo")
PILOT_MODULES = ["CornerDerivedPrefixCoverProbeReview","CornerDerivedPrefixInteriorProbeReview","CornerDerivedPrefixExteriorProbeReview"]


def stamp():
    return datetime.now(timezone.utc).isoformat()


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def save(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".new")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    temporary.replace(path)


def git(root, *args):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0")
    return subprocess.check_output(["git", "-C", str(root), *args], env=env,
                                   text=True, timeout=30).strip()


def lean_code(text):
    """Remove nested block comments, line comments and strings before token checks.

    This narrow static gate supplements exact source hashes and kernel axiom
    reports. It is not advertised as a general-purpose Lean security parser.
    """
    result = []
    i = 0
    depth = 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                result.extend("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                result.extend("  ")
                i += 2
            else:
                result.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            result.extend("  ")
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            result.extend(" " * (end - i))
            i = end
        elif text[i] == '"':
            result.append(" ")
            i += 1
            closed = False
            while i < len(text):
                if text[i] == "\\":
                    result.extend("  ")
                    i += 2
                elif text[i] == '"':
                    result.append(" ")
                    i += 1
                    closed = True
                    break
                else:
                    result.append("\n" if text[i] == "\n" else " ")
                    i += 1
            require(closed, "Unclosed Lean string")
        else:
            result.append(text[i])
            i += 1
    require(depth == 0, "Unclosed Lean block comment")
    return "".join(result)


def source_policy(path):
    code = lean_code(Path(path).read_text())
    tokens = set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", code))
    forbidden = sorted(tokens & FORBIDDEN_TOKENS)
    require(not forbidden, "Prohibited helper token(s): " + ", ".join(forbidden))
    require(re.search(r"#\s*eval\b", code) is None, "Helper #eval is prohibited")
    namespaces = []
    declarations = []
    for line in code.splitlines():
        stripped = line.strip()
        opened = re.fullmatch(r"namespace\s+([A-Za-z_][A-Za-z_0-9.]*)", stripped)
        if opened:
            namespaces.append(opened.group(1))
        elif re.fullmatch(r"end(?:\s+[A-Za-z_][A-Za-z_0-9.]*)?", stripped):
            require(bool(namespaces), "Unexpected top-level end in pinned helper")
            namespaces.pop()
        declaration = re.match(r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z_0-9.]*)\b", stripped)
        if declaration:
            declarations.append(".".join(namespaces + [declaration.group(1)]))
    require(not namespaces, "Unclosed helper namespace")
    return {"prohibited_tokens_absent": True, "declared_theorems": declarations}


def request(packet):
    data = json.loads((packet / "helper-request.json").read_text())
    require(data["packet_kind"] == PACKET_KIND and data["packet_revision"] == PACKET_REVISION,
            "Expected the isolated clause-derived northwest prefix probes v2 request")
    require(data["pins"] == PINS, "Request pins changed")
    require(data["compilation_mode"] == "fresh_source" and data["binary_dependency_reuse"] is False,
            "This packet requires fresh compilation; prior evidence is documentary only")
    require([m["name"] for m in data["modules"]] == MODULES, "Module order changed")
    require(data["research_helpers_only"] is True and data["full_root_accepted"] is False
            and data["official_checked"] is False and data["publication_ready"] is False,
            "Scope markers changed")
    require(data["total_theorem_count"] == THEOREM_COUNT
            and data["new_theorem_count"] == NEW_THEOREM_COUNT
            and data["dependency_theorem_count"] == DEPENDENCY_THEOREM_COUNT, "Theorem totals changed")
    require(sha(packet / "build_certificate.py") == "08a75da3d5a2ef58f2d72931063634e9514764c9db260814d472e9e5d3d98a49", "Input generator changed")
    resources = data["resource_policy"]
    require(resources["memory_guard_mode"] == MEMORY_GUARD_MODE
            and resources["charged_memory_abort_kib"] == CHARGED_MEMORY_ABORT_KIB
            and resources["charged_memory_abort_bytes"] == CHARGED_MEMORY_ABORT_BYTES
            and resources["expected_cgroup_memory_max_bytes"] == EXPECTED_CGROUP_MEMORY_MAX_BYTES
            and resources["cgroup_namespace"] == "private"
            and resources["required_memory_measurement_fail_closed"] is True
            and resources["process_rss_guard_enabled"] is False
            and resources["parallel_compiles"] == 1
            and data["pilot_modules"] == PILOT_MODULES, "Serial charged-memory guard contract changed")
    require(sha(packet / "generate_prefix_pilot.py") == "086acf1755ce94e2dcda643f30c2bc62b929d772bfb940e37a51e1e5ff68507b", "Prefix generator changed")
    require(sha(packet / "reference/clause-witness-replay.py") == "a0f08557b62d7d6b2c1b923134703928c62365683f13be92ab87895fcbd5a142", "Clause mirror changed")
    require(sha(packet / "prefix-interval-plan.json") == "760e0fc0ff0cff1466228d30da23cdadb1a053d6711be77002c78f556e062fd7", "Prefix interval plan changed")
    plan = json.loads((packet / "prefix-interval-plan.json").read_text())
    require(plan["prefix_rows"] == 53840 and plan["block_count"] == 215
            and plan["full_scan_execution_enabled"] is False, "Unexpected full-prefix scope")
    cursor = 0
    for block in plan["blocks"]:
        require(block["start"] == cursor and 0 < block["count"] <= 256
                and block["covers"] <= 3
                and block["end_exclusive"] == block["start"] + block["count"],
                "Invalid gap-free block plan")
        cursor = block["end_exclusive"]
    require(cursor == 53840 and len(plan["blocks"]) == 215, "Incomplete prefix interval plan")
    seen = []
    loaded = {STATEMENT_MODULE, "Mathlib", "Std.Sat.CNF", "Mathlib.Data.Finset.Card", "Mathlib.Data.List.FinRange", "Lean.Elab.Tactic.Omega", "Mathlib.Data.Nat.Bitwise", "Mathlib.Tactic.SplitIfs"}
    for module in data["modules"]:
        name = module["name"]
        require(module["source"] == "derived/" + name + ".lean", "Unexpected source path")
        path = packet / module["source"]
        require(module["sha256"] == MODULE_HASHES[name] == sha(path), "Source hash changed: " + name)
        require(path.stat().st_size == module["bytes"], "Source size changed: " + name)
        policy = source_policy(path)
        imports = re.findall(r"^import\s+(\S+)\s*$", lean_code(path.read_text()), re.M)
        require(imports == module["imports"] == MODULE_IMPORTS[name], "Import inventory mismatch: " + name)
        require(set(imports) <= loaded, "Unknown or non-topological import: " + name)
        require(module["local_imports"] == [item for item in imports if item in MODULES],
                "Local dependency inventory mismatch: " + name)
        loaded.add(name)
        require(policy["declared_theorems"] == module["declarations"], "Theorem inventory mismatch: " + name)
        seen.extend(module["declarations"])
    require(len(seen) == THEOREM_COUNT and len(set(seen)) == THEOREM_COUNT,
            "Expected exactly 116 distinct helper theorems")
    require(sha(packet / "reference/pinned-statement.lean") == PINS["statement_sha256"], "Reference statement changed")
    require(sha(packet / "reference/lake-manifest.json") == PINS["manifest_sha256"], "Reference manifest changed")
    return data


def checker_bindings(canonical):
    require(git(canonical, "rev-parse", "HEAD") == PINS["canonical_commit"], "Canonical commit mismatch")
    for tree in ("tools", "data"):
        require(git(canonical, "rev-parse", "HEAD:" + tree) == PINS[tree + "_tree"], "Canonical tree mismatch: " + tree)
    bindings = {}
    for path in CHECKER_FILES + [STATEMENT]:
        blob = git(canonical, "rev-parse", "HEAD:" + path)
        require(git(canonical, "hash-object", path) == blob, "Modified canonical source: " + path)
        bindings[path] = {"git_blob": blob, "sha256": sha(canonical / path)}
    require(bindings[STATEMENT]["git_blob"] == PINS["statement_blob"] and
            bindings[STATEMENT]["sha256"] == PINS["statement_sha256"], "Target statement changed")
    return bindings


def formal_bindings(formal, dependencies=False):
    require(git(formal, "rev-parse", "HEAD") == PINS["formal_commit"], "Formal Conjectures commit mismatch")
    require(sha(formal / "lake-manifest.json") == PINS["manifest_sha256"], "Manifest changed")
    require((formal / "lean-toolchain").read_text().strip() == PINS["lean_toolchain"], "Toolchain declaration changed")
    manifest = json.loads((formal / "lake-manifest.json").read_text())
    expected = {p["name"]: p["rev"] for p in manifest["packages"]}
    require(expected["mathlib"] == PINS["mathlib_commit"], "Mathlib pin mismatch")
    heads = {}
    if dependencies:
        heads = {name: git(formal / ".lake/packages" / name, "rev-parse", "HEAD") for name in expected}
        require(heads == expected, "Installed dependency HEADs differ from the frozen manifest")
    return manifest, heads


def prepare(args):
    packet, original, formal, canonical, results = [Path(p).resolve() for p in
        [args.packet, args.original, args.formal, args.canonical, args.results]]
    results.mkdir(parents=True, exist_ok=True)
    data = request(packet)
    bindings = checker_bindings(canonical)
    formal_bindings(formal)
    require(git(original, "rev-parse", "HEAD") == PINS["source_commit"], "Original helper source commit mismatch")
    original_bindings = {}
    for name in ORIGINAL_MODULES:
        relative = ORIGINAL_PREFIX + name + ".lean"
        require(sha(original / relative) == MODULE_HASHES[name], "Original helper differs: " + name)
        blob = git(original, "rev-parse", "HEAD:" + relative)
        require(git(original, "hash-object", relative) == blob, "Original checkout was modified")
        original_bindings[name] = {"path": relative, "git_blob": blob, "sha256": MODULE_HASHES[name]}
    destination = formal / STAGED
    require(not destination.exists(), "Unexpected preexisting staged statement")
    destination.parent.mkdir(exist_ok=True)
    shutil.copyfile(canonical / STATEMENT, destination)
    lakefile = formal / "lakefile.toml"
    original_lakefile = lakefile.read_bytes()
    require(b'name = "OMAStatements"' not in original_lakefile, "Unexpected preexisting statement library")
    lakefile.write_bytes(original_lakefile + b'\n[[lean_lib]]\nname = "OMAStatements"\nglobs = ["OMAStatements.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    (results / "source").mkdir(exist_ok=True)
    for module in data["modules"]:
        shutil.copyfile(packet / module["source"], results / "source" / (module["name"] + ".lean"))
    for name in ["helper-request.json", "source-provenance.json", "run_hosted.py", "run_hosted.sh", "build_certificate.py", "generate_prefix_pilot.py", "prefix-interval-plan.json"]:
        shutil.copyfile(packet / name, results / name)
    shutil.copyfile(packet / "reference/clause-witness-replay.py", results / "clause-witness-replay.py")
    shutil.copyfile(canonical / STATEMENT, results / "pinned-statement.lean")
    shutil.copyfile(formal / "lake-manifest.json", results / "lake-manifest.json")
    (results / "formal-original-lakefile.toml").write_bytes(original_lakefile)
    save(results / "source-validation.json", {
        "verified_at_utc": stamp(), "pins": PINS, "source_pins_passed": True,
        "helper_source_policy_passed": True, "theorem_count": THEOREM_COUNT,
        "module_count": len(MODULES), "packet_kind": PACKET_KIND, "packet_revision": PACKET_REVISION,
        "original_helper_bindings": original_bindings, "canonical_bindings_before": bindings,
        "formal_lakefile_before_sha256": hashlib.sha256(original_lakefile).hexdigest(),
        "formal_lakefile_staged_sha256": sha(lakefile),
        "evidence_commit": os.environ.get("GITHUB_SHA"),
        "request_sha256": sha(packet / "helper-request.json"),
        "driver_sha256": sha(Path(__file__)), "shell_sha256": sha(packet / "run_hosted.sh"),
        "official_checker_sources_modified": False, "official_checker_run": False,
        "canonical_statement_unmodified": True,
        "statement_main_is_admitted": True, "helper_axiom_audit_still_required": True,
        "scope": "Conditional helpers only; no official target verdict.",
    })


def parse_messages(path):
    messages, bad_lines = [], []
    if path.exists():
        for index, line in enumerate(path.read_text().splitlines(), 1):
            if not line.strip():
                continue
            try:
                message = json.loads(line)
                require(isinstance(message, dict), "Compiler message must be an object")
                messages.append(message)
            except (json.JSONDecodeError, ValueError):
                bad_lines.append(index)
    return messages, bad_lines


def bounded_ascii(path, maximum=4096):
    """Required bounded pseudo-file read; callers fail closed on any error."""
    descriptor = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_CLOEXEC)
    try:
        raw = os.read(descriptor, maximum + 1)
    finally:
        os.close(descriptor)
    require(bool(raw) and len(raw) <= maximum, "Missing or oversized measurement: " + str(path))
    return raw.decode("ascii")


def cgroup_integer(name):
    raw = bounded_ascii(CGROUP_ROOT / name, 128).strip()
    require(re.fullmatch(r"[0-9]+", raw) is not None,
            "Expected numeric cgroup bytes: " + name)
    return int(raw)


def read_charged_memory():
    """Read the container cgroup's charged memory, in bytes, without fallback."""
    maximum = cgroup_integer("memory.max")
    require(maximum == EXPECTED_CGROUP_MEMORY_MAX_BYTES,
            "Cgroup memory.max differs from the pinned 6-GiB container limit")
    return cgroup_integer("memory.current")


def read_cgroup_memory_events():
    raw = bounded_ascii(CGROUP_ROOT / "memory.events")
    values = {}
    for line in raw.splitlines():
        fields = line.split()
        require(len(fields) == 2 and re.fullmatch(r"[0-9]+", fields[1]) is not None,
                "Malformed memory.events line")
        require(fields[0] not in values, "Duplicate memory.events field")
        values[fields[0]] = int(fields[1])
    require({"low", "high", "max", "oom", "oom_kill"} <= set(values),
            "Incomplete memory.events measurement")
    return raw


def validate_cgroup_memory():
    """Bind the required memory files to this private cgroup v2 namespace."""
    membership = bounded_ascii(PROC_SELF_CGROUP)
    require(membership.strip() == "0::/", "Expected private cgroup v2 namespace root")
    mountinfo = bounded_ascii(PROC_SELF_MOUNTINFO, 262144)
    matches = []
    for line in mountinfo.splitlines():
        before, separator, after = line.partition(" - ")
        fields, tail = before.split(), after.split()
        if separator and len(fields) >= 6 and len(tail) >= 3:
            if fields[4] == str(CGROUP_ROOT) and tail[0] == "cgroup2":
                require(fields[3] == "/", "Cgroup mount does not expose the private namespace root")
                matches.append(line)
    require(len(matches) == 1, "Expected exactly one cgroup2 mount at the required path")
    current = read_charged_memory()
    events = read_cgroup_memory_events()
    return {"validated": True, "mode": MEMORY_GUARD_MODE,
            "cgroup_path": str(CGROUP_ROOT), "proc_self_cgroup": membership,
            "cgroup2_mountinfo": matches[0], "cgroup_namespace": "private",
            "unit": "bytes", "memory_max_bytes": EXPECTED_CGROUP_MEMORY_MAX_BYTES,
            "memory_current_bytes": current,
            "charged_memory_abort_kib": CHARGED_MEMORY_ABORT_KIB,
            "charged_memory_abort_bytes": CHARGED_MEMORY_ABORT_BYTES,
            "memory_events": events, "measurement_fallback": False}


def process_memory_diagnostics(pid):
    """Optional process diagnostics; these values never enforce the guard."""
    try:
        value = Path("/proc/" + str(pid) + "/status").read_text()
        found = {}
        for field, key in (("VmHWM", "peak_rss_kib"), ("RssAnon", "rss_anon_kib")):
            match = re.search(r"^" + field + r":\s+(\d+)\s+kB$", value, re.M)
            found[key] = int(match.group(1)) if match else None
        return found
    except OSError:
        return {"peak_rss_kib": None, "rss_anon_kib": None}


def compile_one(lean, name, source, out, env, cap, deadline):
    log, err = out / (name + ".jsonl"), out / (name + ".stderr.log")
    obj = out / "build" / (name + ".olean")
    require(not obj.exists(), "Fresh module object already exists")
    cmd = [lean,"-j1","--json","-DautoImplicit=false","-DmaxHeartbeats=1000000",
           "-DmaxRecDepth=4096","-o",str(obj),str(source)]
    started = time.monotonic()
    remaining = max(0.0, min(cap,deadline-started))
    started_utc = stamp()
    end_utc = (datetime.now(timezone.utc)+timedelta(seconds=remaining)).isoformat()
    stopped, code, pid, rss, anon = None, 125, None, None, None
    before, after = None, None
    current_before, current_after, sampled_max = None, None, None
    samples, measurement_error = 0, None

    def sample():
        nonlocal sampled_max, samples
        current = read_charged_memory()
        sampled_max = max(sampled_max or 0, current)
        samples += 1
        return current

    with log.open("w") as stdout, err.open("w") as stderr:
        if remaining <= 0:
            stopped = "compile_deadline"
        else:
            try:
                before = read_cgroup_memory_events()
                current_before = sample()
                if current_before > CHARGED_MEMORY_ABORT_BYTES:
                    stopped = "charged_memory_limit"
            except (OSError, UnicodeError, ValueError) as exc:
                measurement_error = str(exc)
                stopped = "charged_memory_measurement_unavailable"
            if stopped is None:
                p = subprocess.Popen(cmd,cwd=source.parent,env=env,stdout=stdout,stderr=stderr,
                                     start_new_session=True)
                pid = p.pid
                while p.poll() is None:
                    diagnostics = process_memory_diagnostics(pid)
                    if diagnostics["peak_rss_kib"] is not None:
                        rss = max(rss or 0, diagnostics["peak_rss_kib"])
                    if diagnostics["rss_anon_kib"] is not None:
                        anon = max(anon or 0, diagnostics["rss_anon_kib"])
                    try:
                        current = sample()
                        if current > CHARGED_MEMORY_ABORT_BYTES:
                            stopped = "charged_memory_limit"
                    except (OSError, UnicodeError, ValueError) as exc:
                        measurement_error = str(exc)
                        stopped = "charged_memory_measurement_unavailable"
                    if stopped is None and time.monotonic()-started >= remaining:
                        stopped = "module_timeout" if remaining == cap else "compile_deadline"
                    elif stopped is None and shutil.disk_usage(out).free < RESERVE_BYTES:
                        stopped = "disk_reserve"
                    if stopped:
                        try: os.killpg(pid,signal.SIGTERM)
                        except ProcessLookupError: pass
                        try: p.wait(timeout=2)
                        except subprocess.TimeoutExpired:
                            try: os.killpg(pid,signal.SIGKILL)
                            except ProcessLookupError: pass
                            p.wait()
                        break
                    time.sleep(0.2)
                code = p.wait()
            try:
                current_after = sample()
                after = read_cgroup_memory_events()
                if stopped is None and current_after > CHARGED_MEMORY_ABORT_BYTES:
                    stopped = "charged_memory_limit"
            except (OSError, UnicodeError, ValueError) as exc:
                measurement_error = str(exc)
                if stopped is None:
                    stopped = "charged_memory_measurement_unavailable"
    messages,bad = parse_messages(log)
    errors = [m for m in messages if m.get("severity") == "error"]
    measurements_valid = (measurement_error is None and samples >= 2
                          and current_before is not None and current_after is not None
                          and before is not None and after is not None)
    ok = (code == 0 and stopped is None and measurements_valid and not errors and not bad
          and obj.is_file() and obj.stat().st_size > 0)
    row = {"module":name,"command":cmd,"timeout_seconds":remaining,"configured_cap_seconds":cap,
        "started_utc":started_utc,"deadline_utc":end_utc,"elapsed_seconds":time.monotonic()-started,
        "exit_code":code,"stopped_for":stopped,"kernel_compile_success":bool(ok),
        "fresh_kernel_compilation_performed":pid is not None,
        "compilation_mode":"fresh_source","fresh_compile_invoked":pid is not None,"scheduler_action":"compile",
        "source_sha256":sha(source),"stdout_sha256":sha(log),"stderr_sha256":sha(err),
        "compiler_errors":errors,"json_parse_error_lines":bad,"process_id":pid,
        "memory_guard_mode":MEMORY_GUARD_MODE,"charged_memory_abort_kib":CHARGED_MEMORY_ABORT_KIB,
        "charged_memory_abort_bytes":CHARGED_MEMORY_ABORT_BYTES,
        "cgroup_memory_max_bytes":EXPECTED_CGROUP_MEMORY_MAX_BYTES,
        "cgroup_memory_current_bytes_before":current_before,"cgroup_memory_current_bytes_after":current_after,
        "cgroup_memory_current_max_sampled_bytes":sampled_max,"charged_memory_sample_count":samples,
        "charged_memory_measurements_valid":measurements_valid,"charged_memory_measurement_error":measurement_error,
        "peak_rss_kib":rss,"sampled_peak_rss_anon_kib":anon,"process_rss_guard_enabled":False,
        "cgroup_memory_events_before":before,"cgroup_memory_events_after":after}
    if ok: row["olean_sha256"] = sha(obj)
    elif obj.exists():
        row["unaccepted_object_sha256"] = sha(obj)
        obj.rename(out / (name + ".unaccepted.olean"))
    return row


def audit_source(data):
    names = [name for module in data["modules"] for name in module["declarations"]]
    return ("".join("import " + module["name"] + "\n" for module in data["modules"])
            + "\n" + "".join("#check " + name + "\n#print axioms " + name + "\n" for name in names))


def skipped_module(name, source, output, reason, blocked_by=()):
    """Record a real scheduling decision, never a compiler or proof success."""
    log = output / (name + ".jsonl")
    stderr_log = output / (name + ".stderr.log")
    log.write_text("")
    stderr_log.write_text("Compilation not invoked: " + reason +
                          ("; blocked by " + ", ".join(blocked_by) if blocked_by else "") + "\n")
    return {"module": name, "command": [], "timeout_seconds": 0,
            "compilation_mode": "fresh_source", "fresh_compile_invoked": False,
            "elapsed_seconds": 0, "exit_code": 125,
            "stopped_for": reason, "scheduler_action": "skip",
            "blocked_by": list(blocked_by), "kernel_compile_success": False,
            "source_sha256": sha(source), "compiler_errors": [],
            "json_parse_error_lines": [], "stdout_sha256": sha(log),
            "stderr_sha256": sha(stderr_log)}


def module_results(lean, modules, packet, output, env, deadline):
    """Continue independent modules; block every failed local dependency."""
    previous = {}
    for module in modules:
        name = module["name"]
        source = packet / module["source"]
        dependencies = module["local_imports"]
        blocked = [dep for dep in dependencies
                   if previous.get(dep, {}).get("kernel_compile_success") is not True]
        if blocked:
            row = skipped_module(name, source, output, "failed_local_dependencies", blocked)
        elif time.monotonic() >= deadline:
            row = skipped_module(name, source, output, "module_deadline_exhausted")
        elif shutil.disk_usage(output).free < RESERVE_BYTES:
            row = skipped_module(name, source, output, "disk_reserve")
        else:
            row = compile_one(lean, name, source, output, env, MODULE_SECONDS[name], deadline)
            row["scheduler_action"] = "compile"
            row["blocked_by"] = []
        row["local_imports"] = dependencies
        previous[name] = row
        yield row


def compile_helpers(args):
    packet, formal, output = [Path(p).resolve() for p in [args.packet, args.formal, args.output]]
    deadline = time.monotonic() + COMPILE_SECONDS
    module_deadline = deadline - AUDIT_SECONDS
    data = request(packet)
    manifest, dependency_heads = formal_bindings(formal, dependencies=True)
    require(sha(formal / STAGED) == PINS["statement_sha256"], "Staged statement changed")
    validation = json.loads((output / "source-validation.json").read_text())
    require(sha(formal / "lakefile.toml") == validation["formal_lakefile_staged_sha256"], "Staged Lake configuration changed")
    require(validation["request_sha256"] == sha(packet / "helper-request.json"), "Request changed after preparation")
    statement_object = formal / ".lake/build/lib/lean/OMAStatements/S_oeis_a214294.olean"
    require(statement_object.is_file(), "Statement object missing")
    try:
        memory_validation = validate_cgroup_memory()
        memory_validation["checked_at_utc"] = stamp()
        save(output / "cgroup-memory-validation.json", memory_validation)
    except (OSError, UnicodeError, ValueError) as exc:
        save(output / "cgroup-memory-validation.json", {
            "validated": False, "checked_at_utc": stamp(), "mode": MEMORY_GUARD_MODE,
            "cgroup_path": str(CGROUP_ROOT), "measurement_fallback": False,
            "error": str(exc), "lean_compilation_invoked": False})
        raise
    version = subprocess.check_output([args.lean, "--version"], text=True, timeout=15).strip()
    require("version 4.33.1," in version and ("commit " + PINS["lean_commit"] + ",") in version,
            "Compiler release mismatch")
    (output / "build").mkdir(parents=True, exist_ok=True)
    paths = [output / "build", formal / ".lake/build/lib/lean"]
    paths += [formal / ".lake/packages" / p["name"] / ".lake/build/lib/lean" for p in manifest["packages"]]
    env = dict(os.environ, LEAN_PATH=":".join(map(str, paths)), LEAN_ABORT_ON_PANIC="1")
    ledger = {"started_utc": stamp(), "research_helpers_only": True,
              "compilation_mode": "fresh_source", "binary_dependency_reuse": False,
              "parallel_compiles": 1, "memory_guard_mode": MEMORY_GUARD_MODE,
              "charged_memory_abort_kib": CHARGED_MEMORY_ABORT_KIB,
              "charged_memory_abort_bytes": CHARGED_MEMORY_ABORT_BYTES,
              "expected_cgroup_memory_max_bytes": EXPECTED_CGROUP_MEMORY_MAX_BYTES,
              "process_rss_guard_enabled": False, "cgroup_memory_validation": memory_validation,
              "official_checked": False, "full_root_accepted": False,
              "lean_version": version, "dependency_heads": dependency_heads,
              "runtime_pins_verified": True, "source_hashes_verified": True,
              "statement_olean_sha256": sha(statement_object),
              "absolute_compile_budget_seconds": COMPILE_SECONDS,
              "module_compile_budget_seconds": COMPILE_SECONDS - AUDIT_SECONDS,
              "audit_reserve_seconds": AUDIT_SECONDS,
              "free_space_reserve_bytes": RESERVE_BYTES,
              "diagnostic_continuation": True,
              "modules": [], "all_modules_compiled": False}
    save(output / "compile-ledger.json", ledger)
    for row in module_results(args.lean, data["modules"], packet, output, env, module_deadline):
        ledger["modules"].append(row)
        save(output / "compile-ledger.json", ledger)
        print(json.dumps(row), flush=True)
    rows = ledger["modules"]
    successful = {row["module"] for row in rows if row["kernel_compile_success"] is True}
    ledger["all_modules_compiled"] = len(rows) == len(MODULES) and successful == set(MODULES)
    audit_modules = [module for module in data["modules"] if module["name"] in successful]
    ledger["audit_scope"] = ("all_modules" if ledger["all_modules_compiled"] else
                             "successful_modules_only" if audit_modules else "none")
    ledger["audit_module_names"] = [module["name"] for module in audit_modules]
    ledger["audit_theorem_names"] = [name for module in audit_modules for name in module["declarations"]]
    audit = output / "A214294IndependentHelperAudit.lean"
    audit.write_text(audit_source({"modules": audit_modules}))
    ledger["audit_source_sha256"] = sha(audit)
    save(output / "compile-ledger.json", ledger)
    if not audit_modules:
        ledger["audit"] = skipped_module("A214294IndependentHelperAudit", audit, output,
                                          "no_successfully_compiled_modules")
    elif time.monotonic() >= deadline:
        ledger["audit"] = skipped_module("A214294IndependentHelperAudit", audit, output,
                                          "audit_deadline_exhausted")
    elif shutil.disk_usage(output).free < RESERVE_BYTES:
        ledger["audit"] = skipped_module("A214294IndependentHelperAudit", audit, output,
                                          "disk_reserve")
    else:
        ledger["audit"] = compile_one(args.lean, "A214294IndependentHelperAudit", audit, output,
                                      env, AUDIT_SECONDS, deadline)
        ledger["audit"]["scheduler_action"] = "compile"
    ledger["finished_utc"] = stamp()
    save(output / "compile-ledger.json", ledger)
    if not ledger["all_modules_compiled"] or not ledger["audit"]["kernel_compile_success"]:
        raise SystemExit(1)


def summarize(args):
    packet, results = [Path(p).resolve() for p in [args.packet, args.results]]
    data = request(packet)
    names = [name for module in data["modules"] for name in module["declarations"]]
    def read_if(name):
        path = results / name
        return json.loads(path.read_text()) if path.is_file() else {}
    ledger = read_if("compile-ledger.json")
    validation = read_if("source-validation.json")
    memory_validation = read_if("cgroup-memory-validation.json")
    integrity = read_if("post-validation.json")
    messages, bad_lines = parse_messages(results / "A214294IndependentHelperAudit.jsonl")
    reports = {}
    duplicate_reports = []
    for name in names:
        pattern = re.compile(r"^'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
        for message in messages:
            match = pattern.fullmatch(str(message.get("data", "")).strip())
            if match:
                if name in reports:
                    duplicate_reports.append(name)
                reports[name] = [] if match.group(1) is None else [x.strip() for x in match.group(1).split(",") if x.strip()]
    rows = ledger.get("modules", [])
    measurements = [r for r in rows if r.get("module") in PILOT_MODULES]
    measured = (len(measurements) == len(PILOT_MODULES)
                and all(r.get("kernel_compile_success") is True
                        and r.get("charged_memory_measurements_valid") is True
                        and r.get("memory_guard_mode") == MEMORY_GUARD_MODE
                        and r.get("charged_memory_abort_bytes") == CHARGED_MEMORY_ABORT_BYTES
                        and r.get("cgroup_memory_max_bytes") == EXPECTED_CGROUP_MEMORY_MAX_BYTES
                        and r.get("charged_memory_measurement_error") is None
                        and r.get("stopped_for") is None
                        and r.get("charged_memory_sample_count", 0) >= 2
                        and isinstance(r.get("cgroup_memory_current_max_sampled_bytes"), int)
                        and 0 < r["cgroup_memory_current_max_sampled_bytes"] <= CHARGED_MEMORY_ABORT_BYTES
                        for r in measurements))
    compiled = (measured and args.exit_code == 0 and [r.get("module") for r in rows] == MODULES
                and all(r.get("kernel_compile_success") is True and r.get("fresh_compile_invoked") is True
                        and r.get("source_sha256") == MODULE_HASHES[r["module"]] for r in rows)
                and memory_validation.get("validated") is True
                and memory_validation.get("mode") == MEMORY_GUARD_MODE
                and memory_validation.get("memory_max_bytes") == EXPECTED_CGROUP_MEMORY_MAX_BYTES
                and memory_validation.get("charged_memory_abort_bytes") == CHARGED_MEMORY_ABORT_BYTES
                and memory_validation.get("measurement_fallback") is False
                and ledger.get("memory_guard_mode") == MEMORY_GUARD_MODE
                and ledger.get("charged_memory_abort_bytes") == CHARGED_MEMORY_ABORT_BYTES
                and ledger.get("process_rss_guard_enabled") is False
                and ledger.get("compilation_mode") == "fresh_source"
                and ledger.get("binary_dependency_reuse") is False
                and ledger.get("all_modules_compiled") is True
                and ledger.get("audit_scope") == "all_modules"
                and ledger.get("audit_module_names") == MODULES
                and ledger.get("audit_theorem_names") == names
                and ledger.get("audit", {}).get("kernel_compile_success") is True
                and not bad_lines and not any(m.get("severity") == "error" for m in messages))
    allowed = (set(reports) == set(names) and not duplicate_reports
               and all(set(axioms) <= ALLOWED_AXIOMS for axioms in reports.values()))
    pinned = (validation.get("source_pins_passed") is True and validation.get("pins") == PINS
              and validation.get("helper_source_policy_passed") is True
              and validation.get("request_sha256") == sha(packet / "helper-request.json")
              and ledger.get("runtime_pins_verified") is True
              and integrity.get("all_inputs_unchanged") is True
              and ledger.get("dependency_heads", {}).get("mathlib") == PINS["mathlib_commit"])
    receipt = {"kind": "independent_conditional_helpers", "created_utc": stamp(),
               "target": "oeis-a214294", "research_helpers_only": True,
               "official_checked": False, "official_tools_check_sh_run": False,
               "full_root_accepted": False, "publication_ready": False,
               "packet_kind": PACKET_KIND, "packet_revision": PACKET_REVISION,
               "compilation_mode": "fresh_source", "binary_dependency_reuse": False,
               "pilot_charged_memory_measurements_passed": bool(measured),
               "memory_guard_mode": MEMORY_GUARD_MODE,
               "charged_memory_abort_bytes": CHARGED_MEMORY_ABORT_BYTES,
               "cgroup_memory_validation": memory_validation,
               "full_scan_execution_enabled": False,
               "pilot_prefix_rows": 623, "planned_full_prefix_rows": 53840,
               "module_count": len(MODULES), "theorem_count": THEOREM_COUNT,
               "new_theorem_count": NEW_THEOREM_COUNT,
               "dependency_theorem_count": DEPENDENCY_THEOREM_COUNT,
               "kernel_compile_success": bool(compiled), "axioms_allowed": bool(allowed),
               "pinned_inputs_verified": bool(pinned), "helper_check_passed": bool(compiled and allowed and pinned),
               "exit_code": args.exit_code, "pins": PINS, "axioms": reports,
               "missing_axiom_reports": sorted(set(names) - set(reports)),
               "duplicate_axiom_reports": duplicate_reports, "audit_json_parse_error_lines": bad_lines,
               "diagnostic_audit_scope": ledger.get("audit_scope", "not_run"),
               "observed_axiom_report_count": len(reports),
               "diagnostic_compiled_modules": [r.get("module") for r in rows if r.get("kernel_compile_success") is True],
               "diagnostic_failed_modules": [r.get("module") for r in rows if r.get("scheduler_action") == "compile" and r.get("kernel_compile_success") is not True],
               "diagnostic_skipped_modules": [r.get("module") for r in rows if r.get("scheduler_action") == "skip"],
               "compile_ledger": ledger, "evidence_commit": validation.get("evidence_commit"),
               "request_sha256": sha(packet / "helper-request.json"), "source_sha256": MODULE_HASHES,
               "limitations": [
                   "This request verifies source-pinned northwest-catalog semantic helpers and the generic positive-RUP checker soundness, not the concrete catalog proof trace.",
                   "Every helper object in this receipt was freshly compiled; historical artifact records authorize no binary reuse.",
                   "Only three bounded blocks (623 rows) are checked. The 215-interval plan is not a complete 53,840-row kernel certificate.",
                   "Charged cgroup memory is sampled serially in bytes and required for acceptance; VmHWM/RssAnon are optional diagnostics, not limits. No two-worker headroom is inferred.",
                   "The sampled maximum may miss a spike between samples; the independent 6-GiB cgroup hard limit remains unchanged.",
                   "A partial axiom audit following a failure is not whole-request success.",
                   "No complete A214294 solution, official target verdict, publication intent or lease disposition is supplied.",
               ]}
    save(results / "research-helper-receipt.json", receipt)
    print(json.dumps(receipt, indent=2))
    return 0 if receipt["helper_check_passed"] else 1


def postcheck(args):
    packet, canonical, formal, results = [Path(p).resolve() for p in [args.packet, args.canonical, args.formal, args.results]]
    request(packet)
    validation = json.loads((results / "source-validation.json").read_text())
    bindings = checker_bindings(canonical)
    require(bindings == validation["canonical_bindings_before"], "Canonical inputs changed during execution")
    formal_bindings(formal, dependencies=True)
    require(sha(formal / STAGED) == PINS["statement_sha256"], "Statement changed during execution")
    require(sha(formal / "lakefile.toml") == validation["formal_lakefile_staged_sha256"], "Lake setup changed during execution")
    require(sha(packet / "run_hosted.py") == validation["driver_sha256"], "Driver changed")
    require(sha(packet / "run_hosted.sh") == validation["shell_sha256"], "Shell changed")
    save(results / "post-validation.json", {"verified_at_utc": stamp(), "all_inputs_unchanged": True,
        "canonical_bindings_after": bindings, "official_checker_sources_modified": False,
        "official_checker_run": False, "official_checked": False})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    prep = sub.add_parser("prepare")
    for name in ["packet", "original", "formal", "canonical", "results"]:
        prep.add_argument("--" + name, required=True)
    compile_parser = sub.add_parser("compile")
    for name in ["packet", "formal", "output", "lean"]:
        compile_parser.add_argument("--" + name, required=True)
    receipt = sub.add_parser("receipt")
    for name in ["packet", "results"]:
        receipt.add_argument("--" + name, required=True)
    receipt.add_argument("--exit-code", required=True, type=int)
    post = sub.add_parser("postcheck")
    for name in ["packet", "canonical", "formal", "results"]:
        post.add_argument("--" + name, required=True)
    args = parser.parse_args()
    if args.mode == "prepare":
        prepare(args)
    elif args.mode == "compile":
        compile_helpers(args)
    elif args.mode == "postcheck":
        postcheck(args)
    else:
        return summarize(args)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
