#!/usr/bin/env python3
"""Authenticate an adaptive D2 q leaf and reuse the unchanged Compact14 encoder.

Session sess-20261214-0605-46fb. This separate entrypoint accepts the reviewed
seven-source adaptive profile and preserves the raw adaptive header. It never
changes the baseline CLI or turns a conditional cell into a full donor proof.
Source generation and exact Python arithmetic are not Lean acceptance.
"""
from pathlib import Path, PurePosixPath
from hashlib import sha256, sha1
from fractions import Fraction
import argparse
import copy
import importlib.util
import json
import os
import re
import sys

sys.dont_write_bytecode = True
SESSION = "sess-20261214-0605-46fb"
BASE_SHA = "1a71f4af557b6d5103e9949d9b34bc4f5233543373aa6b921fb48ea04c2e36d8"
SOURCE_COMMIT = "5dc0757d57264c3de290a5d5d418a75d24dd82c7"
SEED_REL = "independent/exact-sos/recovered-root/right-seed.json"
SEED_SHA = "5339d17dc83b26806e03af549bdcfceaf42011f3d852786e0fc76862f2bf909c"
ROOT_REL = "independent/exact-sos/recovered-root/node-00001.json"
ROOT_SHA = "83681b821aeaa80afb8aca4cbb9a43d2f9c5de678af4476b8fa1437d2055fa60"
ROOT_BLOB = "17bd271af9231f494353965b18ec2d55cfd8fe49"
PROFILE = "adaptive_24_to_36_right_root_5dc0757"
SOURCE_PINS = {
    "independent/solver-review/adaptive_frontier.py":
        "92af8e14914b4bdfe42567ef3deb3dae3e0ccfbf07cae4183f843570cb2faf6b",
    "independent/solver-review/adaptive_squares.py":
        "e53e70706670ed925f2e11ad2f718c40e92a2d2c33ad375dab1ef2d398039cbd",
    "search/sos/recursive_sos.py":
        "795b74c01cd0bf885df63aed677c666ad28a65641aea389c83b3603a26b24d3d",
    "search/sos/recursive_complete.py":
        "54db52632c46cde49c7cc4cd5e729f005141def4f8e9fa8ec4dd9228dcfccd30",
    "search/sos/complete_candidates.py":
        "c6f49ee0a0f6f31ecacd137bc56384a8d1e5f1e03a157d5febb0a8fb38862189",
    "inputs/rlt_search.py":
        "a959a8f0627ba3bd288ecb40dd63a62677b0940dfe7034a60b01c0576cf5445c",
    "inputs/verify.py":
        "28293ba0138b4609f4ba11358f3fc7457cfc444d990814feb2840e24f4fc3667",
}
RULE = {"base_rounds": 24, "max_rounds": 36, "extension_threshold": "201/5000",
        "batch_size": 6, "square_scales": [1, 2, 3, 4, 6, 8]}
BIND_KEYS = ("domain", "sources", "seed_path", "seed_input_sha256",
             "adaptive_rule", "split_mode", "scope")
CONTEXT_KEYS = BIND_KEYS + ("binding", "session_id", "seed_source", "seed_original_binding")
PREFIX = "verification/erdos128/session-46fb"
MODULE_RE = re.compile(r"E128Session46fb\.[A-Za-z][A-Za-z0-9_]*")
ATTEMPT_RE = re.compile(r"[a-z0-9][a-z0-9-]{0,79}")
RECORD_RE = re.compile(r"(?:node|leaf)-([0-9]{5,8})\.json")
HASH_RE = re.compile(r"[0-9a-f]{64}")
MAX_FILE = 4 * 1024 * 1024
MAX_SNAPSHOT_BYTES = 64 * 1024 * 1024


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(raw):
    return sha256(raw).hexdigest()


def git_blob(raw):
    return sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()


def packed(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)


def json_bytes(obj):
    return (json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()


def file_bytes(path, expected=None, limit=MAX_FILE):
    p = Path(path)
    require(not p.is_symlink() and p.is_file(), "regular input file required: " + str(p))
    require(p.stat().st_size <= limit, "input size budget exceeded")
    raw = p.read_bytes()
    require(len(raw) <= limit, "input grew past size budget")
    if expected is not None:
        require(type(expected) is str and HASH_RE.fullmatch(expected), "SHA256 required")
        require(digest(raw) == expected, "input hash differs: " + str(p))
    return raw


def safe_file(root, rel):
    require(type(rel) is str and rel and "\\" not in rel, "canonical relative file required")
    parts = PurePosixPath(rel).parts
    require(str(PurePosixPath(rel)) == rel and not rel.startswith("/") and
            all(x not in ("", ".", "..") for x in parts), "unsafe relative file")
    root = Path(root)
    require(not root.is_symlink() and root.is_dir(), "ordinary materialization directory required")
    root = root.resolve(strict=True)
    p = root
    for part in parts:
        p = p / part
        require(not p.is_symlink(), "symlink input component forbidden")
    require(p.resolve(strict=True).is_relative_to(root), "input escaped materialization root")
    return p


def load_base(path):
    raw = file_bytes(path, BASE_SHA)
    # Execute the already reviewed fixed bytes, never any adaptive search script.
    spec = importlib.util.spec_from_loader("compact14_unchanged_encoder_46fb", loader=None)
    base = importlib.util.module_from_spec(spec)
    base.__file__ = str(Path(path).resolve())
    exec(compile(raw, base.__file__, "exec"), base.__dict__)
    require(base.N == 14 and base.SCALE == 40, "unexpected encoder interface")
    return base


def path_rows(base, path):
    require(type(path) is list and len(path) <= 233, "bounded signed path required")
    rows = []
    for item in path:
        require(type(item) is list and len(item) == 2, "path row arity")
        a, b = base.vec(item[0]), base.frac(item[1])
        require(any(a), "zero signed path normal")
        rows.append((a, b))
    return rows


def negate_row(base, row):
    path_rows(base, [row])
    return [[-x for x in row[0]], str(-base.frac(row[1]))]


def validate_context(base, ctx):
    require(type(ctx) is dict and set(ctx) == set(CONTEXT_KEYS), "adaptive context fields differ")
    require(ctx["domain"] == base.DOMAIN, "exact oriented D2 domain required")
    require(ctx["adaptive_rule"] == RULE, "reviewed adaptive rule required")
    require(ctx["scope"] == "conditional_frontier" and ctx["split_mode"] == "dual-capacity",
            "adaptive conditional scope required")
    require(ctx["session_id"] == SESSION, "session differs")
    require(ctx["seed_input_sha256"] == SEED_SHA and
            ctx["seed_original_binding"] == base.BASELINE_BINDING, "seed binding differs")
    path_rows(base, ctx["seed_path"])
    require(len(ctx["seed_path"]) == 1, "right-root seed must contain exactly one row")
    source = ctx["seed_source"]
    suffix = "/" + SEED_REL
    require(type(source) is str and source.endswith(suffix), "seed source suffix differs")
    original_root = source[:-len(suffix)]
    p = PurePosixPath(original_root)
    require(original_root.startswith("/") and str(p) == original_root and
            all(x not in ("", ".", "..") for x in p.parts[1:]) and
            "\\" not in original_root, "noncanonical original runtime root")
    expected_sources = {original_root + "/" + rel: h for rel, h in SOURCE_PINS.items()}
    require(ctx["sources"] == expected_sources, "all seven adaptive source bindings required")
    expected_binding = digest(packed({k: ctx[k] for k in BIND_KEYS}).encode())
    require(ctx["binding"] == expected_binding, "adaptive context digest differs")
    return original_root


def validate_record(base, record, context, name):
    require(type(record) is dict, "record must be an object")
    require(all(record.get(k) == context[k] for k in CONTEXT_KEYS), "record context differs")
    require("alpha" not in record and "depth" not in record, "baseline record header rejected")
    match = RECORD_RE.fullmatch(name)
    require(match is not None and type(record.get("node")) is int and
            record["node"] == int(match.group(1)) and record["node"] > 0, "record name/node mismatch")
    relative = record.get("relative_path")
    path_rows(base, relative)
    path_rows(base, record.get("path"))
    require(type(record.get("relative_depth")) is int and
            record["relative_depth"] == len(relative), "relative depth differs")
    require(record["path"] == context["seed_path"] + relative, "global signed path lost seed or relative rows")
    if name.startswith("node-"):
        require("tree" not in record and "split" in record, "split record shape differs")
        path_rows(base, [record["split"]])
    else:
        require("split" not in record and type(record.get("tree")) is list and
                len(record["tree"]) == 2 and record["tree"][0] == "q", "closed adaptive q leaf required")


def validate_seed(base, context, seed, parent):
    require(seed.get("kind") == "SYNTHETIC_D2_ROOT_RIGHT_FRONTIER_SEED" and
            seed.get("synthetic") is True and seed.get("original_cached_record") is False,
            "unaltered synthetic seed required")
    require(seed.get("coverage_claim") is False and seed.get("lean_kernel_verdict") is False,
            "seed carries a proof claim")
    require(seed.get("domain") == base.DOMAIN and seed.get("alpha") == "2/5" and
            seed.get("sources") == base.BASELINE_SOURCES and
            seed.get("binding") == base.BASELINE_BINDING, "original seed profile differs")
    require(seed.get("session_id") == SESSION and seed.get("path") == context["seed_path"],
            "original seed path differs")
    require(parent.get("domain") == base.DOMAIN and parent.get("sources") == base.BASELINE_SOURCES and
            parent.get("binding") == base.BASELINE_BINDING and parent.get("alpha") == "2/5",
            "original parent profile differs")
    require(parent.get("node") == 1 and parent.get("depth") == 0 and parent.get("path") == [],
            "original root record differs")
    prov = seed.get("provenance", {})
    require(prov.get("parent_sha256") == ROOT_SHA and prov.get("parent_recovered_git_blob") == ROOT_BLOB and
            prov.get("parent_split") == parent.get("split") and prov.get("branch") == "le",
            "seed parent provenance differs")
    require(seed["path"] == [negate_row(base, parent["split"])], "seed is not the exact root-right branch")


def authenticate(base, args):
    input_raw = file_bytes(args.input, args.input_sha256)
    selection_raw = file_bytes(args.selection, args.selection_sha256)
    audit_raw = file_bytes(args.audit, args.audit_sha256)
    record, selection, audit = map(base.read_json, (input_raw, selection_raw, audit_raw))
    context = selection.get("context")
    original_root = validate_context(base, context)
    require(selection.get("source_commit") == SOURCE_COMMIT and
            selection.get("session_id") == SESSION, "selection source commit/session differs")
    require(selection.get("seed_sha256") == SEED_SHA and selection.get("seed_path") == context["seed_path"] and
            selection.get("source_root_record_sha256") == ROOT_SHA, "selection seed/root differs")
    pins = selection.get("source_pins", {})
    for rel, h in {**SOURCE_PINS, SEED_REL: SEED_SHA, ROOT_REL: ROOT_SHA}.items():
        require(pins.get(rel) == h, "selection source pin differs: " + rel)
    for flag in ("lean_acceptance", "complete_D2_proof", "registered_root_proved", "oriented_domain_covered"):
        require(selection.get(flag) is False, "selection has an unexpected proof claim")
    name = Path(args.input).name
    validate_record(base, record, context, name)
    require(name.startswith("leaf-"), "selected input must be a leaf")
    seed_raw = file_bytes(safe_file(args.source_root, SEED_REL), SEED_SHA)
    parent_raw = file_bytes(safe_file(args.source_root, ROOT_REL), ROOT_SHA)
    require(git_blob(parent_raw) == ROOT_BLOB, "original parent Git blob differs")
    seed, parent = map(base.read_json, (seed_raw, parent_raw))
    validate_seed(base, context, seed, parent)
    source_manifest = []
    for rel, h in sorted(SOURCE_PINS.items()):
        path = safe_file(args.source_root, rel)
        raw = file_bytes(path, h)
        source_manifest.append({"relative_path": rel, "declared_path": original_root + "/" + rel,
                                "materialized_path": str(path), "sha256": h, "bytes": len(raw),
                                "git_blob": git_blob(raw), "source_commit": SOURCE_COMMIT,
                                "repository_path": PREFIX + "/" + rel})
    require(audit.get("kind") == "D2_CONDITIONAL_EXACT_MATRIX_CACHE_REVIEW" and
            audit.get("status") == "exact_partial_within_seed", "independent partial audit required")
    for key in ("binding", "domain", "scope", "seed_path", "seed_input_sha256", "session_id"):
        require(audit.get(key) == context[key], "independent audit context differs: " + key)
    require(audit.get("source_bindings") == context["sources"], "audit source bindings differ")
    for flag in ("numeric_solver_acceptance_used", "lean_acceptance", "complete_D2_proof",
                 "registered_root_proved", "oriented_domain_covered"):
        require(audit.get(flag) is False, "audit has an unexpected proof or numeric acceptance claim")
    inventory = audit.get("inventory")
    require(type(inventory) is list and 0 < len(inventory) <= 4096 and
            audit.get("cache_records") == len(inventory), "bounded exact snapshot inventory required")
    by_path, raw_by_name, seen_ids = {}, {}, set()
    total = 0
    for item in inventory:
        require(type(item) is dict and set(item) == {"name", "bytes", "sha256"}, "inventory entry shape differs")
        n = item["name"]
        require(type(n) is str and RECORD_RE.fullmatch(n) and n not in raw_by_name,
                "invalid or duplicate snapshot name")
        require(type(item["bytes"]) is int and 0 < item["bytes"] <= MAX_FILE, "snapshot record size differs")
        raw = file_bytes(safe_file(args.checkpoint, n), item["sha256"])
        require(len(raw) == item["bytes"], "snapshot length differs")
        total += len(raw)
        require(total <= MAX_SNAPSHOT_BYTES, "snapshot byte budget exceeded")
        obj = base.read_json(raw)
        validate_record(base, obj, context, n)
        path_key = packed(obj["path"])
        require(path_key not in by_path and obj["node"] not in seen_ids, "duplicate snapshot path/node")
        seen_ids.add(obj["node"])
        by_path[path_key] = (n, obj)
        raw_by_name[n] = raw
    require(raw_by_name.get(name) == input_raw, "selected record is absent or changed in frozen snapshot")
    ancestry = []
    ancestor_raw = {}
    for depth in range(len(context["seed_path"]), len(record["path"])):
        row = record["path"][depth]
        key = packed(record["path"][:depth])
        require(key in by_path, "missing global-path ancestor")
        n, obj = by_path[key]
        require(n.startswith("node-"), "global-path ancestor is not a split")
        split = obj["split"]
        require(row == split or row == negate_row(base, split), "selected signed row is not a child of its parent")
        ancestry.append({"name": n, "bytes": len(raw_by_name[n]), "sha256": digest(raw_by_name[n]),
                         "node": obj["node"], "global_depth": depth,
                         "path_sha256": digest(packed(obj["path"]).encode()),
                         "split": split, "selected_row": row, "branch": "ge" if row == split else "le"})
        ancestor_raw[n] = raw_by_name[n]
    details = [x for x in audit.get("leaf_details", []) if x.get("record") == name]
    require(len(details) == 1, "selected leaf has no unique independent audit entry")
    detail = details[0]
    require(detail.get("depth") == len(record["path"]) and detail.get("leaf_tag") == "q" and
            detail.get("path_sha256") == digest(packed(record["path"]).encode()) and
            detail.get("matrix_entries_checked") == 196, "independent leaf audit differs")
    separation = record.get("separation")
    require(type(separation) is dict and type(separation.get("rounds")) is int and
            0 <= separation["rounds"] <= RULE["max_rounds"] and
            type(separation.get("extended")) is bool, "bounded adaptive separation metadata required")
    require(separation["extended"] == (separation["rounds"] > RULE["base_rounds"]),
            "extra-round provenance metadata is inconsistent")
    if args.require_extra_rounds:
        require(separation["rounds"] > RULE["base_rounds"], "a genuine extra-round recorded leaf is required")
    return {"record": record, "context": context, "audit_detail": detail,
            "source_manifest": source_manifest, "ancestry": ancestry,
            "ancestor_raw": ancestor_raw, "snapshot_records_authenticated": len(inventory),
            "snapshot_bytes_authenticated": total, "raw": {
                "input-record.json": input_raw, "selection.json": selection_raw,
                "independent-audit.json": audit_raw, "seed-record.json": seed_raw,
                "original-root-record.json": parent_raw}}


def assemble(base, args, authenticated):
    record = authenticated["record"]
    # The accepted encoder receives only the exact original q data and all rows.
    # Adaptive provenance is retained separately; no baseline header is fabricated.
    rows = base.base_rows() + path_rows(base, record["path"])
    data = base.encode_leaf(record["tree"], rows, base.adjacency())
    detail = authenticated["audit_detail"]
    for key in ("products", "halves", "squares"):
        require(detail.get(key) == len(data[key]), "independent audit count differs: " + key)
    require(data["matrix_entries_checked"] == 196 and
            data["integer_matrix_equals_scaled_rational_matrix"] is True and
            data["all_original_coefficients_roundtrip_exact"] is True and
            data["all_capacity_duals_roundtrip_exact"] is True, "exact encoder checks missing")
    lean = base.emit_lean(data, args.module)
    contract = base.emit_contract(data, args.module)
    contract_namespace = "E128Expected46fb." + args.module.split(".")[-1]
    require(contract.count("namespace E128Expected46fb\n") == 1 and
            contract.count("end E128Expected46fb\n") == 1, "literal contract namespace changed")
    # Only qualify the independently literal contract namespace to avoid collisions.
    contract = contract.replace("namespace E128Expected46fb\n", "namespace " + contract_namespace + "\n")
    contract = contract.replace("end E128Expected46fb\n", "end " + contract_namespace + "\n")
    require(len(lean.encode()) <= 524288 and len(contract.encode()) <= 524288, "source byte budget")
    outputs = {**authenticated["raw"], "Candidate.lean": lean.encode(),
               "Expected.lean": contract.encode(), "integer-data.json": json_bytes(data),
               "source-manifest.json": json_bytes(authenticated["source_manifest"]),
               "ancestry.json": json_bytes(authenticated["ancestry"])}
    for name, raw in authenticated["ancestor_raw"].items():
        outputs["ancestry/" + name] = raw
    own_targets = [args.module + ".checked", args.module + ".conditional"]
    contract_targets = [contract_namespace + ".conditional_leaf_type"]
    evidence_prefix = PREFIX + "/independent/compact14-emitter/probes/" + args.attempt
    lean_target = "lemmas/" + args.module.replace(".", "/") + ".lean"
    contract_target = PREFIX + "/harness/contracts/" + args.attempt + ".lean"
    receipt = {
        "schema_version": 1, "session_id": SESSION,
        "status": "EXACT_ADAPTIVE_CONDITIONAL_SOURCE_EMITTED_NOT_LEAN_CHECKED",
        "scope": "conditional_leaf_only", "adaptive_profile": PROFILE,
        "source_commit": SOURCE_COMMIT, "source_domain_binding": record["binding"],
        "input_sha256": digest(authenticated["raw"]["input-record.json"]),
        "input_source_path": str(Path(args.input).resolve()),
        "raw_adaptive_header_preserved": True, "baseline_header_fabricated": False,
        "search_source_file_bytes_verified_in_this_process": True,
        "search_source_count": len(SOURCE_PINS), "declared_search_source_hashes": record["sources"],
        "source_manifest_sha256": digest(outputs["source-manifest.json"]),
        "selection_sha256": digest(authenticated["raw"]["selection.json"]),
        "independent_audit_sha256": digest(authenticated["raw"]["independent-audit.json"]),
        "seed_sha256": SEED_SHA, "synthetic_seed_preserved": True,
        "original_root_sha256": ROOT_SHA, "original_root_git_blob": ROOT_BLOB,
        "snapshot_records_authenticated": authenticated["snapshot_records_authenticated"],
        "snapshot_bytes_authenticated": authenticated["snapshot_bytes_authenticated"],
        "ancestor_splits_authenticated": len(authenticated["ancestry"]),
        "full_signed_path": record["path"],
        "full_signed_path_sha256": digest(packed(record["path"]).encode()),
        "seed_path": record["seed_path"], "relative_path": record["relative_path"],
        "adaptive_rule": record["adaptive_rule"], "recorded_separation": record["separation"],
        "floating_bounds_used_for_acceptance": False,
        "generator_sha256": digest(file_bytes(__file__)),
        "unchanged_integer_encoder_sha256": BASE_SHA,
        "integer_conversion": "unchanged emit_leaf.encode_leaf",
        "generic_dependency_commit": base.GENERIC_COMMIT,
        "domain": base.DOMAIN, "module": args.module, "target_path": lean_target,
        "contract_target": contract_target, "theorems": own_targets,
        "contract_theorems": contract_targets, "evidence_prefix": evidence_prefix,
        "rows": len(rows), "base_rows": 23, "path_rows": len(record["path"]),
        "products": len(data["products"]), "halves": len(data["halves"]),
        "squares": len(data["squares"]), "capacity_duals": 2 * len(data["halves"]),
        "den_digits": data["den_digits"], "max_row_scale": data["max_row_scale"],
        "matrix_entries_checked": 196, "integer_fraction_identity_checked": True,
        "capacity_roundtrips_checked": True,
        "generated_files": {n: {"sha256": digest(raw), "bytes": len(raw)}
                            for n, raw in sorted(outputs.items())},
        "full_D2_donor_proved": False, "Lean_acceptance": False,
        "registered_stock_verdict": None,
    }
    outputs["generation-receipt.json"] = json_bytes(receipt)
    return outputs, receipt


def selfcheck(base):
    # Arithmetic is delegated to the unchanged emitter's own non-grid test.
    base.selfcheck()
    root = "/verified/original-runtime"
    seed = [[ [0,0,0,-1,-1,-1,-1,0,-1,0,0,-1,0,-1], "-1/2" ]]
    ctx = {"domain": base.DOMAIN, "sources": {root + "/" + k: v for k, v in SOURCE_PINS.items()},
           "seed_path": seed, "seed_input_sha256": SEED_SHA, "adaptive_rule": copy.deepcopy(RULE),
           "split_mode": "dual-capacity", "scope": "conditional_frontier",
           "session_id": SESSION, "seed_source": root + "/" + SEED_REL,
           "seed_original_binding": base.BASELINE_BINDING}
    ctx["binding"] = digest(packed({k: ctx[k] for k in BIND_KEYS}).encode())
    require(validate_context(base, ctx) == root, "valid synthetic context rejected")
    failures = 0
    def reject(call):
        nonlocal failures
        try:
            call()
        except (ValueError, KeyError, TypeError):
            failures += 1
        else:
            raise ValueError("negative self-check unexpectedly accepted")
    for key in ("sources", "seed_path", "seed_input_sha256", "adaptive_rule", "scope", "binding"):
        c = copy.deepcopy(ctx)
        del c[key]
        reject(lambda c=c: validate_context(base, c))
    c = copy.deepcopy(ctx); del c["sources"][root + "/independent/solver-review/adaptive_squares.py"]
    reject(lambda: validate_context(base, c))
    c = copy.deepcopy(ctx); c["sources"][root + "/inputs/verify.py"] = "0" * 64
    reject(lambda: validate_context(base, c))
    c = copy.deepcopy(ctx); c["adaptive_rule"]["extension_threshold"] = "0.0402"
    reject(lambda: validate_context(base, c))
    c = copy.deepcopy(ctx); c["sources"] = base.BASELINE_SOURCES; c["binding"] = base.BASELINE_BINDING
    reject(lambda: validate_context(base, c))
    row = [[1] + [0] * 13, "1/2"]
    rec = {**copy.deepcopy(ctx), "node": 35, "relative_depth": 1,
           "relative_path": [row], "path": seed + [row], "tree": ["q", [[], [], []]]}
    validate_record(base, rec, ctx, "leaf-00035.json")
    for changes in ({"path": [row]}, {"relative_depth": 0}, {"depth": 2},
                    {"alpha": "2/5"}, {"node": 36}, {"relative_path": []}):
        r = copy.deepcopy(rec); r.update(changes)
        reject(lambda r=r: validate_record(base, r, ctx, "leaf-00035.json"))
    require(negate_row(base, negate_row(base, row)) == row, "signed-row involution failed")
    reject(lambda: path_rows(base, [[[0]*14, "1/2"]]))
    reject(lambda: path_rows(base, [[[1]+[0]*13, "2/4"]]))
    require(failures == 18, "negative test count differs")
    print(packed({"status": "adaptive_binding_and_path_self_checks_passed",
                  "negative_tests": failures, "unchanged_encoder_sha256": BASE_SHA,
                  "Lean_acceptance": False, "full_D2_donor_proved": False}))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--baseline-emitter", type=Path, required=True)
    p.add_argument("--self-check", action="store_true")
    p.add_argument("--input", type=Path)
    p.add_argument("--input-sha256")
    p.add_argument("--selection", type=Path)
    p.add_argument("--selection-sha256")
    p.add_argument("--audit", type=Path)
    p.add_argument("--audit-sha256")
    p.add_argument("--source-root", type=Path)
    p.add_argument("--checkpoint", type=Path)
    p.add_argument("--output", type=Path)
    p.add_argument("--module", default="E128Session46fb.Compact14Adaptive35")
    p.add_argument("--attempt", default="compact14-adaptive35-local-01")
    p.add_argument("--require-extra-rounds", action="store_true")
    args = p.parse_args()
    base = load_base(args.baseline_emitter)
    if args.self_check:
        selfcheck(base)
        return
    for name in ("input", "input_sha256", "selection", "selection_sha256", "audit",
                 "audit_sha256", "source_root", "checkpoint", "output"):
        require(getattr(args, name) is not None, "missing required argument --" + name.replace("_", "-"))
    require(MODULE_RE.fullmatch(args.module) is not None, "one flat owned module required")
    require(ATTEMPT_RE.fullmatch(args.attempt) is not None, "canonical owned attempt required")
    out = args.output
    require(not out.exists() and not out.is_symlink(), "refuse to overwrite output")
    require(out.parent.is_dir() and not out.parent.is_symlink() and
            out.parent.resolve() == out.parent.absolute(), "ordinary existing output parent required")
    authenticated = authenticate(base, args)
    outputs, receipt = assemble(base, args, authenticated)
    # Create only after every input binding and exact arithmetic check succeeds.
    out.mkdir()
    (out / "ancestry").mkdir()
    for name, raw in outputs.items():
        with (out / name).open("xb") as stream:
            stream.write(raw)
    print(packed({k: receipt[k] for k in (
        "status", "module", "input_sha256", "rows", "path_rows", "products", "halves", "squares",
        "matrix_entries_checked", "ancestor_splits_authenticated", "Lean_acceptance",
        "full_D2_donor_proved")}))
    print(packed({"output": str(out.resolve()), "files": len(outputs),
                  "receipt_sha256": digest(outputs["generation-receipt.json"])}))


if __name__ == "__main__":
    main()

