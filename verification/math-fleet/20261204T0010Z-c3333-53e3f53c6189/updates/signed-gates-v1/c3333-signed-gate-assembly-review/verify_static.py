#!/usr/bin/env python3
"""Offline source, real dependency receipt, and exact saved-row validation."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re

MODULE = "SignedGateAssembly35Review"
NAMESPACE = "Packing35.SignedGateAssemblyReview"
SOURCE_SHA = "0ca2fd74c7481a1b44dbc01059a00d81d94821e7ba9aa236bd6cace7e8d0adcc"
THEOREMS = ["substituteLiteral_eval", "substituteClause_eval", "substituteCNF_eval",
            "halfInstance_iff", "fullInstance_iff", "gate_arithmetic", "assemble_eval_iff",
            "assemble_arithmetic", "concrete_formula_eq", "concrete_outputs", "concrete_arithmetic"]
GATE_SHA = "67fd6a5e06be07460ffdb38485f6a6ad1313b53b7ae14386c64ba641a106a374"
RECEIPT_SHA = "5236ce8a615969b250b2f9b3d5ceae00e07fcb3c67e632855076267fa8ca01d2"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def lean_code(source: str) -> str:
    out = []
    i = depth = 0
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif source.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            end = len(source) if end < 0 else end
            out.extend(" " * (end - i))
            i = end
        elif source[i] == '"':
            raise AssertionError("Unexpected string in this source")
        else:
            out.append(source[i])
            i += 1
    assert depth == 0
    return "".join(out)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--check-manifest", action="store_true")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    workspace = here.parent
    source = here / (MODULE + ".lean")
    assert sha(source) == SOURCE_SHA
    code = lean_code(source.read_text())
    assert re.findall(r"^import\s+(\S+)", code, re.M) == ["CounterGates35Review"]
    assert re.findall(r"^theorem\s+(\w+)", code, re.M) == THEOREMS
    assert re.findall(r"^#print axioms\s+(\w+)", code, re.M) == THEOREMS
    assert re.findall(r"^namespace\s+(\S+)", code, re.M) == [NAMESPACE]
    assert re.findall(r"^end\s+(\S+)", code, re.M) == [NAMESPACE]
    forbidden = {"sorry", "admit", "native_decide", "axiom", "constant", "unsafe",
                 "extern", "implemented_by", "run_elab", "run_meta", "run_tac",
                 "partial", "debug.skipKernelTC"}
    assert not set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", code)) & forbidden
    assert not re.search(r"#\s*eval\b", code)
    opening = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
    stack = []
    for c in code:
        if c in opening: stack.append(opening[c])
        elif c in opening.values(): assert stack and stack.pop() == c
    assert not stack
    for f in here.rglob("*.json"): json.loads(f.read_text())
    for f in here.rglob("*.py"): ast.parse(f.read_text(), filename=str(f))
    receipt_path = here / "reference/actual-v3-helper-receipt.json"
    assert sha(receipt_path) == RECEIPT_SHA and receipt_path.stat().st_size == 52274
    receipt = json.loads(receipt_path.read_text())
    assert receipt["helper_check_passed"] is False
    assert receipt["diagnostic_audit_scope"] == "successful_modules_only"
    assert receipt["observed_axiom_report_count"] == 149
    assert receipt["evidence_commit"] == "a0eadd18db344d0110803487e46ef3136025d29e"
    gate_source = here / "reference/CounterGates35Review.lean"
    assert sha(gate_source) == GATE_SHA
    gate_names = ["Packing35.CounterGatesReview." + name for name in
                  re.findall(r"^theorem\s+(\w+)", lean_code(gate_source.read_text()), re.M)]
    assert len(gate_names) == 6
    gate_row = next(row for row in receipt["compile_ledger"]["modules"] if row["module"] == "CounterGates35Review")
    assert gate_row["kernel_compile_success"] is True and gate_row["exit_code"] == 0
    assert gate_row["source_sha256"] == receipt["source_sha256"]["CounterGates35Review"] == GATE_SHA
    assert all(name in receipt["axioms"] and set(receipt["axioms"][name]) <= ALLOWED for name in gate_names)
    assert receipt["compile_ledger"]["audit"]["kernel_compile_success"] is True
    artifact = json.loads((here / "reference/actual-v3-artifact-integrity.json").read_text())
    assert artifact["integrity_passed"] is True and artifact["raw_receipt_sha256"] == RECEIPT_SHA
    example = json.loads((here / "concrete-gate.json").read_text())
    original = workspace / example["saved_full_formula"]["path"]
    assert sha(original) == example["saved_full_formula"]["sha256"]
    assert original.stat().st_size == example["saved_full_formula"]["bytes"]
    raw_lines = original.read_text().splitlines()
    assert raw_lines[0] == "p cnf 18642 296256"
    rows = [line for line in raw_lines if line and not line.startswith(("p", "c"))]
    assert len(rows) == 296256
    prefix = ("p cnf 11258 75228\n" + "\n".join(rows[:75228]) + "\n").encode()
    assert hashlib.sha256(prefix).hexdigest() == example["canonical_base_prefix"]["sha256"] == "b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de"
    ledger = workspace / example["source_gate_ledger"]["path"]
    assert sha(ledger) == example["source_gate_ledger"]["sha256"]
    gate = next(json.loads(line) for line in ledger.read_text().splitlines()
                if json.loads(line)["gate_index"] == 129)
    assert gate == example["source_gate_record"]
    assert gate["inputs"] == [-3125, -3124, -3124]
    assert [gate["sum_output"], gate["carry_output"]] == [9409, 9410]
    assert gate["base_clause_rows_inclusive"] == example["selected_rows_inclusive"] == [62339, 62352]
    selected = [list(map(int,line.split())) for line in rows[62338:62352]]
    assert all(row[-1] == 0 for row in selected)
    selected = [row[:-1] for row in selected]
    assert selected == example["selected_signed_clauses"]
    cnf = "p cnf 9410 14\n" + "".join(" ".join(map(str,row)) + " 0\n" for row in selected)
    assert (here / "concrete-gate.cnf").read_text() == cnf
    block = code.split("def concreteFormula : CNF ℕ :=",1)[1].split("theorem concrete_formula_eq",1)[0]
    literals = []
    for line in block.splitlines():
        if line.strip().startswith("[("):
            literals.append([int(n) if sign == "true" else -int(n)
                             for n,sign in re.findall(r"\((\d+), (true|false)\)",line)])
    assert literals == selected and len(literals) == 14
    provenance = json.loads((here / "source-provenance.json").read_text())
    assert provenance["pins"] == receipt["pins"]
    for item in provenance["packet_inputs"]:
        f = here / item["path"]
        assert f.stat().st_size == item["bytes"] and sha(f) == item["sha256"], item["path"]
    for item in provenance["protected_workspace_files"]:
        f = workspace / item["path"]
        assert f.stat().st_size == item["bytes"] and sha(f) == item["sha256"], item["path"]
    result = {"status":"SIGNED_ASSEMBLY_STATIC_REVIEW_PASSED_NEW_SOURCE_UNCOMPILED",
              "module":MODULE,"source_sha256":sha(source),"source_bytes":source.stat().st_size,
              "imports":["CounterGates35Review"],"theorems":[NAMESPACE+"."+n for n in THEOREMS],
              "theorem_count":11,"axiom_print_count":11,"source_policy_and_delimiters_pass":True,
              "dependency_source_kernel_compiled_in_actual_v3":True,
              "dependency_six_reports_allowed_in_actual_v3":True,
              "actual_prior_full_helper_result":False,"actual_dependency_receipt_sha256":RECEIPT_SHA,
              "concrete_gate_index":129,"exact_fourteen_saved_rows_match_lean":True,
              "saved_stronger_formula_prefix_matches_original_base_hash":True,
              "concrete_gate_cnf_sha256":sha(here/"concrete-gate.cnf"),
              "lean_executed":False,"new_source_kernel_checked":False,"network_accessed":False,
              "solver_search_performed":False,"network_audit_rerun":False,
              "complete_network_semantics_proved":False,"official_checked":False,
              "full_root_accepted":False,"publication_ready":False}
    if args.write:(here/"STATIC_REVIEW.json").write_text(json.dumps(result,indent=2)+"\n")
    if args.check_manifest:
        manifest=json.loads((here/"MANIFEST.json").read_text())
        actual={str(f.relative_to(here)) for f in here.rglob("*") if f.is_file() and f != here/"MANIFEST.json"}
        assert actual=={r["path"] for r in manifest["files"]}
        for row in manifest["files"]:
            f=here/row["path"];assert sha(f)==row["sha256"] and f.stat().st_size==row["bytes"]
    print(json.dumps(result,indent=2))

if __name__ == "__main__":main()
