#!/usr/bin/env python3
"""Verify the isolated exact kernel-mode source repair; never execute Lean."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
OLD = "edecf966208d136bc33127c89062fd1e220c63fcc13d9ab2012b13e0326ad8b9"
NEW = "43edc5cc8dc98d69f7679093d7dd313c4c139394ba50c4eaec7626700a397162"
DECIDE = "99e84ce67778157e77d7261aa25b64ed72da16e9d1f60031cf2aa26f5ea6ee68"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def record(path):
    return {"path": path.relative_to(HERE).as_posix(), "bytes": path.stat().st_size,
            "sha256": sha(path)}


def need(test, name):
    if not test:
        raise ValueError(name)


def declarations(code):
    result = {}
    for m in re.finditer(r"^(def|abbrev|theorem)\s+(\w+)\b", code, re.M):
        nxt = re.search(r"^(?:def|abbrev|theorem|#|end)\b", code[m.end():], re.M)
        stop = m.end() + nxt.start() if nxt else len(code)
        text = code[m.start():stop].strip()
        result[m[2]] = {"kind": m[1], "header": text.partition(":=")[0].strip(), "text": text}
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--check-manifest", action="store_true")
    args = ap.parse_args()
    source = HERE / "PatternNormalization35Review.lean"
    old = HERE / "reference/PatternNormalization35Review.v2.lean"
    need(sha(source) == NEW and sha(old) == OLD, "exact old/new source hashes")
    parser = HERE / "reference/verify-static-v1.py"
    need(sha(parser) == "e70b862ae4bbe12656cc0dc89c7204ec5ee060770cac4dbe477a52120f08f45c", "lexical parser hash")
    strip = runpy.run_path(str(parser))["lean_code"]
    before, after = strip(old.read_text()), strip(source.read_text())
    need(len(re.findall(r"\bdecide\b", before)) == 14, "14 original decisions")
    need(len(re.findall(r"\bdecide\s+\+kernel\b", after)) == 14, "14 explicit kernel decisions")
    reverted = re.sub(r"\bdecide\s+\+kernel\b", "decide", after)
    normalize = lambda s: re.sub(r"\s+", " ", s).strip()
    need(normalize(reverted) == normalize(before), "only executable changes are the exact mode substitutions")
    old_decls, new_decls = declarations(before), declarations(after)
    need(old_decls.keys() == new_decls.keys(), "declaration inventory unchanged")
    theorems = [n for n, d in old_decls.items() if d["kind"] == "theorem"]
    need(len(theorems) == 24, "24 public theorems")
    need(all(new_decls[n]["header"] == old_decls[n]["header"] for n in theorems), "all 24 statements unchanged")
    definitions = [n for n, d in old_decls.items() if d["kind"] != "theorem"]
    need(all(new_decls[n] == old_decls[n] for n in definitions), "all definitions and data unchanged")
    need(re.findall(r"^#print axioms\s+(\w+)", after, re.M) == theorems, "exact 24 reports")
    diagnostics = re.findall(r"^#check\s+(\w+)", after, re.M)
    need(len(diagnostics) == 14 and diagnostics == re.findall(r"^#check\s+(\w+)", before, re.M), "unchanged progress checks")
    forbidden = {"sorry", "admit", "native_decide", "axiom", "constant", "unsafe", "extern",
                 "implemented_by", "run_elab", "run_meta", "run_tac", "partial", "debug.skipKernelTC"}
    need(not set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", after)) & forbidden, "no prohibited source tokens")
    need(not re.search(r"#\s*eval\b|\+native\b", after), "no unchecked/native decision path")
    decide_source = HERE / "reference/Lean-Elab-Tactic-Decide.lean"
    need(sha(decide_source) == DECIDE, "exact pinned tactic implementation")
    receipt_path = HERE / "reference/failed-v4-receipt.json"
    need(sha(receipt_path) == "54da1d75fb2f0567a49c8c397649695ffe464a918b3aea1ea5339c0c39c5e762", "genuine failed receipt hash")
    receipt = json.loads(receipt_path.read_text())
    modules = {m["module"]: m for m in receipt["compile_ledger"]["modules"]}
    failed = modules["PatternNormalization35Review"]
    need(failed["source_sha256"] == OLD and failed["exit_code"] == -9 and failed["stopped_for"] is None
         and failed["compiler_errors"] == [] and failed["timeout_seconds"] == 900
         and failed["elapsed_seconds"] == 212.98909539599998, "exact failed module observation")
    events = lambda s: {key: int(value) for key, value in (line.split() for line in s.splitlines())}
    event_before, event_after = map(events, (failed["cgroup_memory_events_before"], failed["cgroup_memory_events_after"]))
    need(all(event_before[k] == 0 for k in ("max", "oom", "oom_kill"))
         and event_after["max"] == 77 and event_after["oom"] == event_after["oom_kill"] == 1,
         "actual cgroup OOM evidence")
    for name, key in [("failed-v4-PatternNormalization35Review.jsonl", "stdout_sha256"),
                      ("failed-v4-PatternNormalization35Review.stderr.log", "stderr_sha256")]:
        p = HERE / "reference" / name
        need(p.stat().st_size == 0 and sha(p) == failed[key], "actual extracted empty compiler output")
    prov = json.loads((HERE / "source-provenance.json").read_text())
    for row in prov["references"]:
        need(record(HERE / row["path"]) == row, "reference " + row["path"])
    for row in prov["protected_files"]:
        p = HERE.parent / row["path"]
        need(p.stat().st_size == row["bytes"] and sha(p) == row["sha256"], "frozen input " + row["path"])
    for p in HERE.rglob("*.json"):
        json.loads(p.read_text())
    for p in HERE.rglob("*.py"):
        ast.parse(p.read_text(), filename=str(p))
    result = {"status": "STATIC_MODE_REPAIR_PASS_V3_UNCOMPILED", "source": record(source),
        "prior_source_sha256": OLD, "only_change": "14 decide-to-decide+kernel substitutions plus status comment",
        "theorems": ["Packing35.PatternNormalizationReview." + n for n in theorems],
        "theorem_count": 24, "axiom_report_count": 24, "source_helper_declarations_added": 0,
        "internally_generated_helpers": "The standard tactic creates checked auxiliary lemmas; existing public axiom reports audit dependencies transitively.",
        "unchanged_definitions": definitions, "all_24_statements_unchanged": True,
        "all_literal_data_unchanged": True, "unchanged_diagnostics": diagnostics,
        "pinned_decide_implementation": record(decide_source),
        "failed_run_id": 47263446052, "failed_receipt_sha256": sha(receipt_path),
        "cgroup_memory_events_before": event_before, "cgroup_memory_events_after": event_after,
        "failure_declaration_localized": False, "lean_executed": False, "kernel_checked": False,
        "official_checked": False, "full_root_accepted": False, "performance_measured": False,
        "runtime_limits_changed": False, "source_policy_changed": False,
        "limitation": "The next actual bounded hosted compile must establish correctness and whether the memory failure is resolved."}
    if args.write:
        (HERE / "STATIC_REVIEW.json").write_text(json.dumps(result, indent=2) + "\n")
    if args.check_manifest:
        manifest = json.loads((HERE / "MANIFEST.json").read_text())
        actual = [record(p) for p in sorted(HERE.rglob("*")) if p.is_file() and p.name != "MANIFEST.json"]
        need(actual == manifest["files"], "frozen manifest")
    print(json.dumps({k: result[k] for k in ("status", "source", "theorem_count", "axiom_report_count", "kernel_checked")}, indent=2))


if __name__ == "__main__":
    main()
