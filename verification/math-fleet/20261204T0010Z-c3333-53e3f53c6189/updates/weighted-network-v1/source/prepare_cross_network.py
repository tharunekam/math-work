#!/usr/bin/env python3
"""Prepare one exact, uncompiled cross-network soundness source from pinned data."""
from pathlib import Path
from collections import Counter
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parent
PINS = {
    "c3333-counter-network-review/networks.json": "80a511b974a30bb6f86a1878036af2cc8e10c41104609c75ebc881ec2701b0ad",
    "c3333-counter-network-review/gates.jsonl": "5d3f7906d3111ef4c16cb5a087dbdf523626833ee9c5a5b75b0dd6233cdc187f",
    "c3333-counter-gates-review-v2/gate-tables.json": "dafe432d0fb27c1efbec48bbd459d6cc6d4d45b009216cd136b7bbb52280d400",
    "c3333-direct-rup-witnesses/base.cnf": "b25a92d87681181f5fe6658f9eacc64efd7fd1280ef8e2c8a7dba06022a74906",
    "c3333-signed-gate-assembly-review-v2/SignedGateAssembly35Review.lean": "476a78faecb4e67ba4836b6d0e5242750a40ddc5f885eaef35294283cf1e91db",
    "c3333-counter-gates-review-v2/CounterGates35Review.lean": "67fd6a5e06be07460ffdb38485f6a6ad1313b53b7ae14386c64ba641a106a374",
    "bridge-observations/47267141299/recovered/research-helper-receipt.json": "dcaa3b3f00c8f857024f5ffb629d0f655a531e8069c390057a11f294cc3e89f8",
    "bridge-observations/47267141299/artifact-integrity.json": "f286a2c9dffbd248451e51afafbb0b31d8986b1f1d51de5c415e6977a8164212",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = [f"cross_level_{level}_conservation" for level in range(6)] + [
    "cross_gates_conservation", "cross_formula_eq", "cross_units_iff",
    "cross_units_value", "cross_exact_three"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encoded(obj):
    return (json.dumps(obj, indent=2) + "\n").encode()


def source_inputs():
    raw = {}
    for name, expected in PINS.items():
        data = (WORKSPACE / name).read_bytes()
        assert digest(data) == expected, name
        raw[name] = data
    network = json.loads(raw["c3333-counter-network-review/networks.json"])[0]
    all_gates = [json.loads(line) for line in raw["c3333-counter-network-review/gates.jsonl"].splitlines()]
    gates = all_gates[:66]
    assert network["network_index"] == 0 and network["label"] == "cross_exact_three"
    assert network["initial_signed_literals"] == list(range(1082, 1151))
    assert network["gate_index_range_zero_based"] == [0, 66]
    assert network["gate_clause_rows_inclusive"] == [60494, 61389]
    assert network["exact_unit_rows_inclusive"] == [61390, 61396]
    assert network["exact_target"] == 3
    assert all(g["network_index"] == 0 and g["gate_index"] == i for i, g in enumerate(gates))
    lines = raw["c3333-direct-rup-witnesses/base.cnf"].decode().splitlines()
    assert lines[0] == "p cnf 18642 296256"
    rows = [line for line in lines if line and not line.startswith(("p", "c"))]
    assert len(rows) == 296256
    base = ("p cnf 11258 75228\n" + "\n".join(rows[:75228]) + "\n").encode()
    assert len(base) == 1208041
    assert digest(base) == "b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de"
    selected = [list(map(int, line.split())) for line in rows[60493:61396]]
    assert len(selected) == 903 and all(c[-1] == 0 for c in selected)
    selected = [c[:-1] for c in selected]
    schemas = {g["gate"]: g["clauses"] for g in json.loads(raw["c3333-counter-gates-review-v2/gate-tables.json"])["gates"]}
    instantiated = []
    for i, gate in enumerate(gates):
        assert gate["allocator_before"] == 9150 + 2 * i
        assert gate["allocator_after"] == 9152 + 2 * i
        assert [gate["sum_output"], gate["carry_output"]] == [9151 + 2 * i, 9152 + 2 * i]
        assert all(0 < x <= gate["allocator_before"] for x in gate["inputs"])
        substitutions = gate["inputs"] + [gate["sum_output"], gate["carry_output"]]
        actual = [[substitutions[abs(lit)-1] * (1 if lit > 0 else -1) for lit in clause]
                  for clause in schemas[gate["kind"]]]
        first, last = gate["base_clause_rows_inclusive"]
        assert first == 60494 + len(instantiated) and last == first + len(actual) - 1
        assert actual == selected[first-60494:last-60493]
        instantiated.extend(actual)
    assert len(instantiated) == 896
    assert selected[896:] == network["exact_units"] == [[9217], [9251], [-9267], [-9275], [-9279], [-9281], [-9282]]
    outputs = network["output_bits_low_to_high"]
    assert outputs == [9217, 9251, 9267, 9275, 9279, 9281, 9282]
    assert network["exact_units"] == [[v if ((3 >> i) & 1) else -v] for i, v in enumerate(outputs)]
    levels = [[g for g in gates if g["input_level"] == k] for k in range(6)]
    assert [len(group) for group in levels] == [34, 17, 8, 4, 2, 1]
    assert sum(levels, []) == gates
    fronts = [network["initial_signed_literals"]]
    level_reviews = []
    for level, group in enumerate(levels):
        available = Counter(fronts[-1])
        carries = []
        relation = Counter()
        for gate in group:
            assert gate["telescoping_weight"] == 2 ** level
            assert gate["sum_level"] == level and gate["carry_level"] == level + 1
            for value, count in Counter(gate["inputs"]).items():
                assert available[value] >= count
                available[value] -= count
                relation[value] += count
            available[gate["sum_output"]] += 1
            carries.append(gate["carry_output"])
            relation[gate["sum_output"]] -= 1
            relation[gate["carry_output"]] -= 2
        assert {x: n for x, n in available.items() if n} == {outputs[level]: 1}
        boundary = Counter(fronts[-1])
        boundary[outputs[level]] -= 1
        for value in carries:
            boundary[value] -= 2
        assert {x: n for x, n in relation.items() if n} == {x: n for x, n in boundary.items() if n}
        level_reviews.append({"level": level, "gates": len(group), "input_occurrences": len(fronts[-1]),
                              "sum_output": outputs[level], "carry_occurrences": len(carries),
                              "symbolic_conservation_identity_verified": True})
        fronts.append(carries)
    assert fronts[-1] == [9282]
    receipt = json.loads(raw["bridge-observations/47267141299/recovered/research-helper-receipt.json"])
    assert receipt["helper_check_passed"] is True
    assert receipt["module_count"] == 5 and receipt["theorem_count"] == 54
    assert receipt["evidence_commit"] == "a78be2d1a88df4fb667b658f2b2dcf30b2e5360e"
    gate_record = next(x for x in receipt["compile_ledger"]["modules"] if x["module"] == "SignedGateAssembly35Review")
    assert gate_record["kernel_compile_success"] is True and gate_record["exit_code"] == 0
    assert gate_record["source_sha256"] == PINS["c3333-signed-gate-assembly-review-v2/SignedGateAssembly35Review.lean"]
    assert all(set(value) <= ALLOWED for value in receipt["axioms"].values())
    artifact = json.loads(raw["bridge-observations/47267141299/artifact-integrity.json"])
    assert artifact["integrity_passed"] is True and artifact["hosted_helper_check_passed"] is True
    assert artifact["raw_receipt_sha256"] == PINS["bridge-observations/47267141299/recovered/research-helper-receipt.json"]
    return raw, network, gates, levels, fronts, selected, level_reviews


def lit(value):
    assert value
    return f"({abs(value)}, {'true' if value > 0 else 'false'})"


def gate_expr(gate):
    values = gate["inputs"] + [gate["sum_output"], gate["carry_output"]]
    return "." + gate["kind"] + " " + " ".join(lit(x) for x in values)


def value_expr(value):
    return f"bitValue assign {value}"


def sum_expr(values):
    assert values
    return " +\n    ".join(value_expr(x) for x in values)


def render_source(network, gates, levels, fronts, selected):
    source = '''import SignedGateAssembly35Review

/-!
Concrete soundness of the exact cross-hole counter network. The 66 stored gates
and all 903 saved clauses are retained in order. Six level equations derive
conservation from the checked signed gate arithmetic; the desired global sum
identity is not a premise. No injectivity of a literal substitution is used.

This newly prepared source is UNCOMPILED. It does not prove auxiliary extension,
physical meanings of the 69 boundary variables, the other 20 counter networks,
the full strengthened CNF, a kernel refutation, or the complete A214294 target.
-/

open Std.Sat
open Packing35.SignedGateAssemblyReview

namespace Packing35.WeightedNetworkReview

def bitValue (assign : ℕ → Bool) (variable : ℕ) : ℕ :=
  CounterGatesReview.bit (literalValue assign (variable, true))

'''
    for k, group in enumerate(levels):
        source += f"/-- Exact ledger gates at level {k}, retaining input occurrence order. -/\n"
        source += f"def crossLevel{k} : List (Gate ℕ) := [\n  "
        source += ",\n  ".join(gate_expr(g) for g in group) + "\n]\n\n"
    source += "def crossGates : List (Gate ℕ) :=\n  " + " ++ ".join(f"crossLevel{k}" for k in range(6)) + "\n\n"
    for k, front in enumerate(fronts):
        source += f"/-- Exact occurrence frontier before level {k}; no occurrences are dropped. -/\n"
        source += f"def crossInput{k} (assign : ℕ → Bool) : ℕ :=\n  {sum_expr(front)}\n\n"
    outputs = network["output_bits_low_to_high"]
    source += "def crossOutputValue (assign : ℕ → Bool) : ℕ :=\n  "
    source += " +\n    ".join(("" if k == 0 else f"{2**k} * ") + value_expr(v) for k, v in enumerate(outputs)) + "\n\n"
    for k, group in enumerate(levels):
        source += f"theorem cross_level_{k}_conservation (assign : ℕ → Bool)\n"
        source += f"    (all : ∀ gate ∈ crossLevel{k}, gate.arithmetic assign) :\n"
        source += f"    crossInput{k} assign = bitValue assign {outputs[k]} + 2 * crossInput{k+1} assign := by\n"
        for j, gate in enumerate(group):
            lhs = " + ".join(value_expr(v) for v in gate["inputs"])
            rhs = value_expr(gate["sum_output"]) + " + 2 * " + value_expr(gate["carry_output"])
            source += f"  have gate{j} : {lhs} = {rhs} := by\n"
            source += f"    exact all ({gate_expr(gate)}) (by simp [crossLevel{k}])\n"
        source += f"  simp only [crossInput{k}, crossInput{k+1}]\n  omega\n\n"
    source += '''/-- Concrete weighted composition of all 66 gate relations. -/
theorem cross_gates_conservation (assign : ℕ → Bool)
    (satisfied : (assemble crossGates).eval assign = true) :
    crossInput0 assign = crossOutputValue assign := by
  have all := assemble_arithmetic assign crossGates satisfied
'''
    for k in range(6):
        source += f"  have level{k} := cross_level_{k}_conservation assign (by\n"
        source += "    intro gate member\n    exact all gate (by simp [crossGates, member]))\n"
    source += "  rw [" + ", ".join(f"level{k}" for k in range(6)) + "]\n"
    source += "  simp only [crossInput6, crossOutputValue]\n  omega\n\n"
    source += "/-- Exact one-based base-CNF rows 61390 through 61396, target 3. -/\n"
    source += "def crossUnits : CNF ℕ :=\n  ⟨#[\n    " + ",\n    ".join("[" + ", ".join(lit(v) for v in c) + "]" for c in selected[896:]) + "\n  ]⟩\n\n"
    source += "/-- Exact one-based base-CNF rows 60494 through 61396, without simplification. -/\n"
    source += "def crossFormula : CNF ℕ :=\n  ⟨#[\n    " + ",\n    ".join("[" + ", ".join(lit(v) for v in c) + "]" for c in selected) + "\n  ]⟩\n\n"
    source += '''theorem cross_formula_eq :
    crossFormula = assemble crossGates ++ crossUnits := by
  have rows : crossFormula.clauses.toList =
      (assemble crossGates ++ crossUnits).clauses.toList := by
    decide +kernel
  exact congrArg (fun clauses : Array (CNF.Clause ℕ) => (⟨clauses⟩ : CNF ℕ))
    (Array.toList_inj.mp rows)

theorem cross_units_iff (assign : ℕ → Bool) :
    crossUnits.eval assign = true ↔
      assign 9217 = true ∧ assign 9251 = true ∧ assign 9267 = false ∧
      assign 9275 = false ∧ assign 9279 = false ∧ assign 9281 = false ∧
      assign 9282 = false := by
  simp only [crossUnits, CNF.eval, ← Array.all_toList, List.all_cons, List.all_nil,
    CNF.Clause.eval_cons, CNF.Clause.eval_nil]
  cases (assign 9217) <;> cases (assign 9251) <;> cases (assign 9267) <;>
    cases (assign 9275) <;> cases (assign 9279) <;> cases (assign 9281) <;>
    cases (assign 9282) <;> decide

theorem cross_units_value (assign : ℕ → Bool)
    (satisfied : crossUnits.eval assign = true) : crossOutputValue assign = 3 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := (cross_units_iff assign).mp satisfied
  simp [crossOutputValue, bitValue, literalValue, CounterGatesReview.bit,
    h0, h1, h2, h3, h4, h5, h6]

/-- Satisfying this exact 903-clause block forces the 69 boundary bits to sum to 3. -/
theorem cross_exact_three (assign : ℕ → Bool)
    (satisfied : crossFormula.eval assign = true) : crossInput0 assign = 3 := by
  rw [cross_formula_eq, CNF.eval_append, Bool.and_eq_true] at satisfied
  exact (cross_gates_conservation assign satisfied.1).trans
    (cross_units_value assign satisfied.2)

'''
    source += "\n".join("#print axioms " + name for name in THEOREMS) + "\n\nend Packing35.WeightedNetworkReview\n"
    return source.encode()


def prepared_files():
    raw, network, gates, levels, fronts, selected, level_reviews = source_inputs()
    source = render_source(network, gates, levels, fronts, selected)
    assert len(source) < 524288
    assert re.findall(rb"^theorem (\w+)", source, re.M) == [name.encode() for name in THEOREMS]
    assert re.findall(rb"^#print axioms (\w+)", source, re.M) == [name.encode() for name in THEOREMS]
    code = re.sub(rb"/-[\s\S]*?-/", b"", source)
    assert not re.search(rb"\b(sorry|admit|axiom|native_decide|unsafe)\b", code)
    assert source.count(b"decide +kernel") == 1
    cnf = ("p cnf 9282 903\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in selected)).encode()
    provenance = {"kind": "exact_cross_network_source_preparation", "status": "UNCOMPILED",
        "source_files": [{"path": name, "bytes": len(raw[name]), "sha256": pin} for name, pin in PINS.items()],
        "base_prefix_sha256": "b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de",
        "selected_clause_rows_inclusive": [60494, 61396], "gate_clause_count": 896,
        "unit_clause_count": 7, "total_clause_count": 903, "gate_count": 66,
        "input_occurrences": 69, "output_bits": 7, "levels": level_reviews,
        "source_sha256": digest(source), "source_bytes": len(source),
        "theorems": ["Packing35.WeightedNetworkReview." + name for name in THEOREMS],
        "theorem_count": len(THEOREMS), "exact_cnf_sha256": digest(cnf),
        "actual_dependency_run": 47267141299, "actual_dependency_reports": 54,
        "dependency_source_status": "genuine_signed_v2_success", "source_bytes_unchanged": True,
        "actual_clause_slice_matches_all_66_schema_instances_and_units": True,
        "six_universal_symbolic_level_identities_verified_in_python": True,
        "global_weighted_identity_is_a_lean_premise": False,
        "solver_or_sampled_assignments_used": False, "lean_executed": False,
        "new_modules_kernel_checked": False, "official_checked": False,
        "full_root_accepted": False, "publication_ready": False,
        "remaining_obligations": ["Actual Lean compilation and axiom audit of this source",
            "Constructive auxiliary extension and its agreement with boundary variables",
            "The other 20 counter networks and their exact suffixes",
            "Physical interpretation of the boundary variables and geometric constraints",
            "Complete strengthened-CNF and kernel certificate connection",
            "The other 39 budget orbits"]}
    files = {
        "WeightedNetwork35Review.lean": source,
        "cross-network.json": encoded(network),
        "cross-gates.jsonl": b"".join((json.dumps(g, separators=(",", ":")) + "\n").encode() for g in gates),
        "cross-clause-block.cnf": cnf,
        "PREPARATION.json": encoded(provenance),
        "reference/SignedGateAssembly35Review.lean": raw["c3333-signed-gate-assembly-review-v2/SignedGateAssembly35Review.lean"],
        "reference/CounterGates35Review.lean": raw["c3333-counter-gates-review-v2/CounterGates35Review.lean"],
        "reference/gate-tables.json": raw["c3333-counter-gates-review-v2/gate-tables.json"],
        "reference/actual-signed-v2-receipt.json": raw["bridge-observations/47267141299/recovered/research-helper-receipt.json"],
        "reference/actual-signed-v2-artifact-integrity.json": raw["bridge-observations/47267141299/artifact-integrity.json"],
    }
    for name, pin in PINS.items():
        assert digest((WORKSPACE / name).read_bytes()) == pin
    return files, provenance


def main():
    assert not (HERE / "MANIFEST.json").exists(), "Do not rewrite a frozen packet"
    files, provenance = prepared_files()
    for name, data in files.items():
        path = HERE / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    print(json.dumps({"source_bytes": provenance["source_bytes"], "source_sha256": provenance["source_sha256"],
                      "reports": provenance["theorem_count"], "gate_count": 66, "clauses": 903,
                      "new_modules_kernel_checked": False}, indent=2))


if __name__ == "__main__":
    main()
