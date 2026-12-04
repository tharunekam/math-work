#!/usr/bin/env python3
"""Pinned conditional Lean helper verification; never an official target verdict.

Only prepare/postcheck/receipt run on the host. compile runs in the network-disabled,
read-only-input container created by run_hosted.sh. No official checker source
is modified or invoked. The canonical admitted statement supplies definitions;
every helper theorem must have a complete permitted-axiom report.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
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
    "CounterCap3Review": "a3cd0eed6f9204183a0a8ff19eada90d7ff4a1c59824bb8fcaab7a1a73e9b693",
    "CornerFiniteBlockerReview": "248ace9c94520155583ea6b54b1c1436990874836dfe43bb597209ace9601d56",
    "Geometry35": "9a16f0da93d20fb2c068d88391e34da84ddad9b6040b1166c40b8cfdb44d915e",
    "Sinz35": "e2bad8430e94ca0ff43cb8656fd384008f06f50d5462449e9e219cfd99aa3ba4",
    "Encoding35": "8d9eb7354e12068395c51555c70e260463224f36507d3bd782bcdcc6c8df58d8",
    "Component35Review": "332d4c30af70bec1c18f8376c62ddf1fc79b20e7ea0917b5ff40ed604a5bee78",
    "Projection35Review": "cd5cb1695f6f7ac3990be65e1f4298451e73d0fbe77dc2931b6eb52ad30e9bf8",
    "RegionEncoding35Review": "927944cad349fca9f288c81cb36f640753caac4643d0c6f199754afcfa1fa791",
    "ConcreteCatalog35Review": "8705d5abad67593147198062226e8e70af445e9288d49b9aeb27714f11483a28",
    "CornerIncidenceReview": "7e0c58444267951f685d6ef0c58946078cb9296bfec4874a487254b293c2c7b4",
    "PhysicalSymmetry35Review": "531263bfd5728b1cbd6be789fc0c26d4d0dd80e6aaf33f9ea00dfb8f85c406ec",
    "PatternCatalogIndex35Review": "402a893766edc2c38d5913590eb4f4a043bed870df75a8b96367f10f80ff95c2",
    "PatternRepresentatives35Review": "547f26b0dd2aa56e1d2d8c324ddf22888707cc78eb1a4874c7f0a911a963633d",
    "PatternBounds35Review": "0c8582d9dd98751f51b59c585c5fff91a14d058559a44df4558201289b295bda",
    "CornerBlockerReview": "49a23a0d105afcb4f964120d759a39e64ac05a44911a3ba42e0e182ba32aabac",
    "CornerBlockerNumericReview": "232710a22c6ca66c36167c92893fb94433e1934868ba8dd9ad6b6d9bde585e9f",
    "CounterCap3SavedReview": "66cdef4d502ffcd452549bd991ddfc9f34241d9535ddc5f806a65a883231df5b",
    "CornerSavedBlockerDataReview": "e0151a80b1554940533b567e0df27001e3c25b6e55c71c6b12f0df7661b84236",
    "CornerSavedBlockerGroup0Review": "b24108a8aa85f487baa6434b7ed1833b8280565ea146ff7e379bcca95ce3196c",
    "CornerSavedBlockerGroup1Review": "a383a02a00a02bdc6319e231b45468758b9ec58f676b2b7aadf2af641cd5b378",
    "CornerSavedBlockerGroup2Review": "4acb3c6b41490669479701723aff956b963126f70806a886564eac785bee50dc",
    "CornerSavedBlockerGroup3Review": "f89244180c71c2175c26045ffd1cc77d713eea849f4a47574ccf058547101378",
    "CornerDenseDoubleReview": "c0da511c41688c347ac7bc90dd6bd218b1d5f0f9c3fb16d3d0c1643030b53bb3",
    "CornerSavedBlockerDouble0Review": "61f981d9cbeeeb7c2e6c816913a00c910acc2d8a4195855063881afc2bc0c835",
    "CornerSavedBlockerDouble1Review": "d1c6389f408f8924cbc5004de09c0befa92830f8f4bc0d33c98e5abdc3e84a04",
    "CornerSavedBlockerDouble2Review": "dd55e0ba88ce362b3bae57c41c7823bf6378ac4d7b62a69652e042914c4d31fd",
    "CornerSavedBlockerDouble3Review": "5133b017854729e454f8f475b416669c1cdb8e7c3d2fceccb2471f9c3382425f",
    "CornerSavedBlockerReview": "02ad6b45c8495186e5f8ae6713aea67d292b71e4e05222f2f8d7266561985685",
    "CatalogInput35": "e0a2c8e838c5dbe0f8969b43fcfbacda72c4aee4f8b974ab11912599461e3b6f",
    "CornerSuffixInputBindingReview": "206cf40fded63065116e872a8246d71214260d8253c6eca7dcb45d15ba9b238c",
    "CatalogDerived35": "5debb87362576706056338c44603cc6a6874adfacbbc9a68b2c36b091430784c",
    "CatalogHints35": "20ffc64b670f059ffedce8c541df9b10aeccb121f486b2482e7a78ddca9a1242",
    "CatalogDatabase35": "11060a53b96148db52edb8f6f178dbd9d1e2ae1634efa2d7817681dd8422be1c",
    "CornerCatalogCompositionReview": "50aa83c747f6aef722f03fa8f89c46964ad4b45edbbc6f081d4c04a3a41f1e60",
    "CornerSmallCatalogReview": "d745341d8abbda6ce3eb5dbd3c25a6bb5c75db9747c6b87baef8f68e08a6e7cd"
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
    "CounterCap3Review": [
        "Std.Sat.CNF",
        "Mathlib.Data.Finset.Card",
        "Mathlib.Data.List.FinRange",
        "Lean.Elab.Tactic.Omega"
    ],
    "CornerFiniteBlockerReview": [
        "Std.Sat.CNF",
        "Mathlib.Data.Finset.Card"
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
    "PhysicalSymmetry35Review": [
        "Geometry35"
    ],
    "PatternCatalogIndex35Review": [
        "PhysicalSymmetry35Review"
    ],
    "PatternRepresentatives35Review": [
        "PatternCatalogIndex35Review"
    ],
    "PatternBounds35Review": [
        "PatternCatalogIndex35Review"
    ],
    "CornerBlockerReview": [
        "CornerFiniteBlockerReview",
        "PatternBounds35Review",
        "PatternRepresentatives35Review"
    ],
    "CornerBlockerNumericReview": [
        "CornerIncidenceReview",
        "CornerBlockerReview",
        "CounterCap3Review"
    ],
    "CounterCap3SavedReview": [
        "CounterCap3Review"
    ],
    "CornerSavedBlockerDataReview": [
        "CornerBlockerReview",
        "Mathlib.Data.List.Forall2"
    ],
    "CornerSavedBlockerGroup0Review": [
        "CornerSavedBlockerDataReview"
    ],
    "CornerSavedBlockerGroup1Review": [
        "CornerSavedBlockerDataReview"
    ],
    "CornerSavedBlockerGroup2Review": [
        "CornerSavedBlockerDataReview"
    ],
    "CornerSavedBlockerGroup3Review": [
        "CornerSavedBlockerDataReview"
    ],
    "CornerDenseDoubleReview": [
        "CornerSavedBlockerDataReview"
    ],
    "CornerSavedBlockerDouble0Review": [
        "CornerDenseDoubleReview"
    ],
    "CornerSavedBlockerDouble1Review": [
        "CornerDenseDoubleReview"
    ],
    "CornerSavedBlockerDouble2Review": [
        "CornerDenseDoubleReview"
    ],
    "CornerSavedBlockerDouble3Review": [
        "CornerDenseDoubleReview"
    ],
    "CornerSavedBlockerReview": [
        "CornerSavedBlockerGroup0Review",
        "CornerSavedBlockerGroup1Review",
        "CornerSavedBlockerGroup2Review",
        "CornerSavedBlockerGroup3Review",
        "CornerSavedBlockerDouble0Review",
        "CornerSavedBlockerDouble1Review",
        "CornerSavedBlockerDouble2Review",
        "CornerSavedBlockerDouble3Review"
    ],
    "CatalogInput35": [
        "CatalogRup35Review"
    ],
    "CornerSuffixInputBindingReview": [
        "CatalogInput35",
        "CounterCap3SavedReview",
        "CornerSavedBlockerReview",
        "CornerBlockerNumericReview"
    ],
    "CatalogDerived35": [
        "CatalogRup35Review"
    ],
    "CatalogHints35": [
        "CatalogRup35Review"
    ],
    "CatalogDatabase35": [
        "CatalogInput35",
        "CatalogDerived35",
        "CatalogHints35"
    ],
    "CornerCatalogCompositionReview": [
        "CatalogDatabase35",
        "CornerSuffixInputBindingReview"
    ],
    "CornerSmallCatalogReview": [
        "CornerCatalogCompositionReview"
    ]
}
ORIGINAL_MODULES = ["Geometry35", "Sinz35", "Encoding35"]
PACKET_KIND = "hosted_northwest_small_catalog_classification"
PACKET_REVISION = 2
THEOREM_COUNT = 238
NEW_THEOREM_COUNT = 123
DEPENDENCY_THEOREM_COUNT = 115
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
    "CounterCap3Review": 180,
    "CornerFiniteBlockerReview": 180,
    "Geometry35": 180,
    "Sinz35": 180,
    "Encoding35": 180,
    "Component35Review": 180,
    "Projection35Review": 180,
    "RegionEncoding35Review": 180,
    "ConcreteCatalog35Review": 180,
    "CornerIncidenceReview": 240,
    "PhysicalSymmetry35Review": 180,
    "PatternCatalogIndex35Review": 180,
    "PatternRepresentatives35Review": 240,
    "PatternBounds35Review": 180,
    "CornerBlockerReview": 180,
    "CornerBlockerNumericReview": 180,
    "CounterCap3SavedReview": 180,
    "CornerSavedBlockerDataReview": 180,
    "CornerSavedBlockerGroup0Review": 180,
    "CornerSavedBlockerGroup1Review": 180,
    "CornerSavedBlockerGroup2Review": 180,
    "CornerSavedBlockerGroup3Review": 180,
    "CornerDenseDoubleReview": 180,
    "CornerSavedBlockerDouble0Review": 180,
    "CornerSavedBlockerDouble1Review": 180,
    "CornerSavedBlockerDouble2Review": 180,
    "CornerSavedBlockerDouble3Review": 180,
    "CornerSavedBlockerReview": 240,
    "CatalogInput35": 180,
    "CornerSuffixInputBindingReview": 240,
    "CatalogDerived35": 180,
    "CatalogHints35": 180,
    "CatalogDatabase35": 180,
    "CornerCatalogCompositionReview": 180,
    "CornerSmallCatalogReview": 180
}
AUDIT_SECONDS = 180
COMPILE_SECONDS = 1980
RESOURCE_POLICY = {
    "module_seconds": MODULE_SECONDS,
    "global_source_seconds": COMPILE_SECONDS - AUDIT_SECONDS,
    "audit_reserve_seconds": AUDIT_SECONDS,
    "global_seconds": COMPILE_SECONDS,
    "memory": "6g",
    "cpus": 2,
}
RESERVE_BYTES = 512 * 1024 * 1024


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
            "Expected the small northwest catalog classification v2 request")
    require(data["pins"] == PINS, "Request pins changed")
    require([m["name"] for m in data["modules"]] == MODULES, "Module order changed")
    require(data["research_helpers_only"] is True and data["full_root_accepted"] is False
            and data["official_checked"] is False and data["publication_ready"] is False,
            "Scope markers changed")
    require(data["total_theorem_count"] == THEOREM_COUNT
            and data["new_theorem_count"] == NEW_THEOREM_COUNT
            and data["dependency_theorem_count"] == DEPENDENCY_THEOREM_COUNT, "Theorem totals changed")
    require(data["resource_policy"] == RESOURCE_POLICY, "Resource policy changed")
    require(sha(packet / "build_certificate.py") == "08a75da3d5a2ef58f2d72931063634e9514764c9db260814d472e9e5d3d98a49", "Input generator changed")
    seen = []
    loaded = {STATEMENT_MODULE, "Mathlib", "Std.Sat.CNF", "Mathlib.Data.Finset.Card", "Mathlib.Data.List.FinRange", "Lean.Elab.Tactic.Omega", "Mathlib.Data.Nat.Bitwise", "Mathlib.Tactic.SplitIfs", "Mathlib.Data.List.Forall2"}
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
            "Expected exactly 238 distinct helper theorems")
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
    for name in ["helper-request.json", "source-provenance.json", "run_hosted.py", "run_hosted.sh"]:
        shutil.copyfile(packet / name, results / name)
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


def read_cgroup_memory_events():
    """Optional bounded raw diagnostics; unavailable data is never a proof gate."""
    try:
        descriptor = os.open("/sys/fs/cgroup/memory.events",
                             os.O_RDONLY | os.O_NONBLOCK | os.O_CLOEXEC)
        try:
            raw = os.read(descriptor, 4097)
        finally:
            os.close(descriptor)
        if not raw or len(raw) > 4096:
            return None
        return raw.decode("ascii")
    except (OSError, UnicodeError):
        return None


def compile_one(lean, name, source, output, env, cap, deadline):
    log = output / (name + ".jsonl")
    stderr_log = output / (name + ".stderr.log")
    object_path = output / "build" / (name + ".olean")
    require(not object_path.exists(), "Refusing to reuse an existing compiled helper")
    command = [lean, "-j1", "--json", "-DautoImplicit=false", "-DmaxHeartbeats=1000000",
               "-DmaxRecDepth=4096", "-o", str(object_path), str(source)]
    started = time.monotonic()
    remaining = max(0.0, min(cap, deadline - started))
    stopped = None
    code = 125
    memory_before = None
    memory_after = None
    with log.open("w") as stdout, stderr_log.open("w") as stderr:
        if remaining <= 0:
            stopped = "compile_deadline"
        else:
            memory_before = read_cgroup_memory_events()
            process = subprocess.Popen(command, cwd=source.parent, env=env, stdout=stdout,
                                       stderr=stderr, start_new_session=True)
            while process.poll() is None:
                if time.monotonic() - started >= remaining:
                    stopped = "module_timeout" if remaining == cap else "compile_deadline"
                elif shutil.disk_usage(output).free < RESERVE_BYTES:
                    stopped = "disk_reserve"
                if stopped:
                    os.killpg(process.pid, signal.SIGTERM)
                    try:
                        process.wait(timeout=2)
                    except subprocess.TimeoutExpired:
                        os.killpg(process.pid, signal.SIGKILL)
                        process.wait()
                    break
                time.sleep(0.2)
            code = process.wait()
            memory_after = read_cgroup_memory_events()
    messages, bad_lines = parse_messages(log)
    errors = [m for m in messages if m.get("severity") == "error"]
    success = (code == 0 and stopped is None and not errors and not bad_lines
               and object_path.is_file() and object_path.stat().st_size > 0)
    row = {"module": name, "command": command, "timeout_seconds": remaining,
           "elapsed_seconds": time.monotonic() - started, "exit_code": code,
           "stopped_for": stopped, "kernel_compile_success": success,
           "source_sha256": sha(source), "compiler_errors": errors,
           "json_parse_error_lines": bad_lines, "stdout_sha256": sha(log),
           "stderr_sha256": sha(stderr_log),
           "cgroup_memory_events_before": memory_before,
           "cgroup_memory_events_after": memory_after}
    if success:
        row["olean_sha256"] = sha(object_path)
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
    version = subprocess.check_output([args.lean, "--version"], text=True, timeout=15).strip()
    require("version 4.33.1," in version and ("commit " + PINS["lean_commit"] + ",") in version,
            "Compiler release mismatch")
    (output / "build").mkdir(parents=True, exist_ok=True)
    paths = [output / "build", formal / ".lake/build/lib/lean"]
    paths += [formal / ".lake/packages" / p["name"] / ".lake/build/lib/lean" for p in manifest["packages"]]
    env = dict(os.environ, LEAN_PATH=":".join(map(str, paths)), LEAN_ABORT_ON_PANIC="1")
    ledger = {"started_utc": stamp(), "research_helpers_only": True,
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
    compiled = (args.exit_code == 0 and [r.get("module") for r in rows] == MODULES
                and all(r.get("kernel_compile_success") is True and r.get("source_sha256") == MODULE_HASHES[r["module"]] for r in rows)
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
                   "The saved counter equality, whole-footprint incidence semantics, and negative/exact blocker facts do not establish complete saved-CNF satisfaction until linked by checked row identities.",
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
