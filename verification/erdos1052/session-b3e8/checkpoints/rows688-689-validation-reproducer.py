#!/usr/bin/env python3
"""Read-only source/parameter review; does not run Lean or generate row witnesses."""
from __future__ import annotations
import ast
import difflib
import hashlib
import json
from pathlib import Path
import re
import sys
import yaml

ROOT = Path(__file__).resolve().parent
INPUT = json.loads((ROOT / "preparation-input.json").read_text())
BASE = ROOT / "baseline"
CLAIM_COMMIT = "e6e24f1ecc1a2cadc252aa7443f4c73d58f896f2"
checks = []

def need(value, message):
    if not value:
        raise RuntimeError(message)
    checks.append(message)

def binding(path):
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def decode_packed(value):
    word = value >> 7
    digits = []
    while word:
        if word & 1:
            digits.append(8)
            word >>= 1
        else:
            digits.append(1 if word & 2 else 0)
            word >>= 2
    expanded = 0
    for digit in reversed(digits):
        expanded = digit + 9 * expanded
    return digits, expanded

def adapt(text, row):
    for old, new in row["mapping"]:
        text = text.replace(old, new)
    for old, new in row["scalar_mapping"]:
        text = re.sub(r"\b" + str(old) + r"\b", str(new), text)
    return text

def theorem_type(text, name):
    match = re.search(r"\btheorem\s+" + name + r"\s*:\s*([\s\S]*?)\s*:=", text)
    need(match is not None, "Located explicit theorem type: " + name)
    result = match.group(1)
    result = result.replace("WitegForest.Mode.ordinary", ".ordinary")
    for prefix in ["WitegRejectedCover.", "WitegNumericInstructions.", "WitegForest."]:
        result = result.replace(prefix, "")
    return re.sub(r"\s+", "", result)

for name, expected in INPUT["baseline_bindings"].items():
    actual = binding(BASE / name)
    need(actual["git_blob"] == expected["blob"] and actual["sha256"] == expected["sha256"]
         and actual["bytes"] == expected["bytes"], "Immutable row680 baseline: " + name)

report = {
    "schema_version": 1, "session_id": "sess-20261214-0606-b3e8",
    "template_commit": INPUT["source_commit"], "claim_commit": CLAIM_COMMIT,
    "scope": "Python/YAML syntax and exact source/parameter/diff review only; no Lean execution or row acceptance",
    "verifier_logic_changed": False, "coordinator_logic_changed": False,
    "rows": {}, "checks": checks,
}
base_pins = json.loads((BASE / "pins.json").read_text())
base_tree = ast.parse((BASE / "run.py").read_text())
for key, row in INPUT["rows"].items():
    rid = int(key)
    directory = ROOT / ("row" + key)
    candidate = row["candidate"]
    claim_text = (directory / "claim.json").read_text()
    claim = json.loads(claim_text)
    need(binding(directory / "claim.json")["git_blob"] == row["claim_blob"], "Immutable owned claim row" + key)
    need(claim == row["claim"], "Complete claim fields unchanged row" + key)
    need(claim["packet_index"] == rid and claim["base"] == candidate["base"]
         and claim["original_index"] == candidate["original_table_index"]
         and claim["mode"] == "ordinary" and claim["search_depth"] == 53,
         "Claim preserves exact row/base/index/mode/depth " + key)
    for script in directory.glob("*.py"):
        source = script.read_text()
        compile(source, str(script), "exec")
        ast.parse(source, filename=str(script))
        need(True, "Python syntax: row" + key + "/" + script.name)
    pins = json.loads((directory / "pins.json").read_text())
    expected = json.loads((BASE / "pins.json").read_text())
    expected["claim"] = claim["lemma"]
    expected["claim_commit"] = CLAIM_COMMIT
    expected["scope"] = "Exact original E1052 H3 packet%d, ordinary index%d/base%d/exponent53: unchanged position, acceptance and semantic closure. No whole-H3, stock checker, publication or merge verdict." % (rid, candidate["original_table_index"], candidate["base"])
    expected["row"] = {
        "packet_index": rid, "mode": candidate["mode"], "base": candidate["base"],
        "original_index": candidate["original_table_index"], "certificate": candidate["certificate"],
        "id": "ordinary-%d-%d" % (candidate["original_table_index"], candidate["base"]),
        "module": "CellOrdinary" + str(candidate["base"]),
        "theorem": candidate["accepted_theorem"], "semantic_theorem": candidate["closed_theorem"],
        "position_theorem": candidate["position_theorem"]}
    expected["expected_encoded_actions"] = candidate["encoded_action_count"]
    expected["original_source"] = {
        "source_path": candidate["source_path"], "bytes": candidate["source_bytes"],
        "git_blob": candidate["source_blob"], "sha256": candidate["source_sha256"]}
    need(pins == expected, "Only explicit row/claim/original-source fields changed in pins row" + key)
    need(pins["dependencies"] == base_pins["dependencies"]
         and pins["limits"] == base_pins["limits"] and pins["lean"] == base_pins["lean"]
         and pins["helper_theorems"] == base_pins["helper_theorems"]
         and pins["chunk_fuel"] == 32 and pins["max_segments"] == 64,
         "All dependencies, runtime, resources, helper audits and segment limits unchanged row" + key)
    need((directory / "verify.py").read_bytes() == (BASE / "verify.py").read_bytes(),
         "Verifier bytes unchanged row" + key)
    diff_parts = []
    mechanical = ["GenerateRow680.lean", "Row680Contract.lean", "generate_modules.py", "run.py", "workflow.yml"]
    for name in mechanical:
        new_name = adapt(name, row)
        before = (BASE / name).read_text()
        after = (directory / new_name).read_text()
        need(adapt(before, row) == after, "Exact parameter-only derivation row" + key + "/" + new_name)
        if name.endswith(".py"):
            need(ast.dump(ast.parse(adapt(before, row))) == ast.dump(ast.parse(after)),
                 "Python AST differs only by explicit parameters row" + key + "/" + new_name)
        diff_parts += list(difflib.unified_diff(before.splitlines(True), after.splitlines(True),
                           fromfile="row680/" + name, tofile="row" + key + "/" + new_name))
    for name in ["pins.json", "README.md"]:
        before = (BASE / name).read_text()
        after = (directory / name).read_text()
        diff_parts += list(difflib.unified_diff(before.splitlines(True), after.splitlines(True),
                           fromfile="row680/" + name, tofile="row" + key + "/" + name))
    diff_file = ROOT / ("row" + key + "-from-row680.diff")
    diff_file.write_text("".join(diff_parts))
    value = int(candidate["certificate"], 16)
    digits, code = decode_packed(value)
    need(len(digits) == pins["expected_encoded_actions"] == candidate["encoded_action_count"],
         "Independent packed opcode count row" + key)
    need(value % 128 == claim["cut_exponent"] == candidate["cut_exponent"]
         and (1 << (value % 128)) == int(claim["cut"]) == int(candidate["cut"]),
         "Original packed cutoff row" + key)
    original = ROOT / "original" / ("CellOrdinary" + str(candidate["base"]) + ".lean")
    actual = binding(original)
    need(actual == {"bytes": candidate["source_bytes"], "sha256": candidate["source_sha256"],
                    "git_blob": candidate["source_blob"]}, "Original source bytes and Git hash row" + key)
    need(original.read_text().count(candidate["certificate"]) == 2,
         "Original source retains exact position/test certificate row" + key)
    guard = (directory / ("Row" + key + "Contract.lean")).read_text()
    for original_name, guard_name in [("position", "position_exact"), ("accepted", "accepted_exact"), ("closed", "closed_exact")]:
        need(theorem_type(original.read_text(), original_name) == theorem_type(guard, guard_name),
             "Independent literal original signature preserved row" + key + ":" + original_name)
    generator = (directory / ("GenerateRow" + key + ".lean")).read_text()
    emitter = (directory / "generate_modules.py").read_text()
    need("([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]," in generator
         and '"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]' in emitter,
         "Original full seed unchanged row" + key)
    need("unless current.1.isEmpty && current.2 == 0 do" in generator
         and 'assert cursors[-1] == [[], 0]' in emitter,
         "Exact terminal cursor gate unchanged row" + key)
    workflow = yaml.load((directory / "workflow.yml").read_text(), Loader=yaml.BaseLoader)
    need(set(workflow["on"]) == {"push"}, "Only push trigger row" + key)
    need(workflow["on"]["push"]["branches"] == ["swarm/problem-Erdos1052.erdos_1052"],
         "Only owned shared branch trigger row" + key)
    prefix = "verification/erdos1052/session-b3e8/row" + key + "/"
    need(all(p == ".github/workflows/e1052-row" + key + "-b3e8.yml" or p.startswith(prefix)
             for p in workflow["on"]["push"]["paths"]), "Only row-owned trigger paths row" + key)
    need(workflow["permissions"] == {"contents": "read"} and workflow["concurrency"]["cancel-in-progress"] == "false",
         "Read-only hosted permissions and no cancellation row" + key)
    job = workflow["jobs"]["exact-row" + key]
    need(job["timeout-minutes"] == "120", "Unchanged workflow wall timeout row" + key)
    original_step = next(s for s in job["steps"] if s.get("with", {}).get("path") == "original")
    need(original_step["with"]["ref"] == pins["dependency_checkout_commit"]
         and candidate["source_path"] in original_step["with"]["sparse-checkout"],
         "Workflow original source checkout binding row" + key)
    publish = {}
    for name in ["GenerateRow" + key + ".lean", "Row" + key + "Contract.lean",
                 "generate_modules.py", "pins.json", "run.py", "verify.py", "README.md", "workflow.yml"]:
        path = directory / name
        repo_path = ".github/workflows/e1052-row" + key + "-b3e8.yml" if name == "workflow.yml" else prefix + name
        publish[repo_path] = binding(path)
    report["rows"][key] = {
        "packet_index": rid, "mode": "ordinary", "base": candidate["base"],
        "original_index": candidate["original_table_index"], "search_depth": 53,
        "cut_exponent": candidate["cut_exponent"], "cut": candidate["cut"],
        "encoded_actions": len(digits), "opcode_counts": {str(d): digits.count(d) for d in sorted(set(digits))},
        "nominal_fuel32_segments": (len(digits) + 31) // 32,
        "seed": {"depth": 55, "lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]},
        "source": actual, "claim_blob": row["claim_blob"], "replacements": publish,
        "normalized_diff": binding(diff_file),
        "actual_row_generation": "not run", "actual_native_proof": "not run",
    }
report["checks_passed"] = len(checks)
report["result"] = "PASSED_SOURCE_PARAMETER_REVIEW_ONLY"
(ROOT / "preparation-review.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
print(json.dumps({"result": report["result"], "checks_passed": len(checks),
                 "rows": {k: {x: v[x] for x in ["base", "original_index", "cut_exponent", "encoded_actions", "nominal_fuel32_segments"]}
                          for k, v in report["rows"].items()}}, indent=2))

