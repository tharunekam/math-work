"""Reproduce the original 9239 peeling data and emit exact Core Lean statements."""
from pathlib import Path
import contextlib
import hashlib
import io
import json
import math
import runpy

ROOT = Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()) as original_stdout:
    d = runpy.run_path(str(ROOT / "original-verify.py"))
(ROOT / "original-stdout.txt").write_text(original_stdout.getvalue())
rows, steps, core = d["rows"], d["steps"], d["edges"]
initial = {}
for p, m in rows:
    for q, e in d["factors"](m).items():
        initial[q] = max(initial.get(q, 0), e)
initial = sorted(initial.items())
core_levels = sorted(d["levels"].items())
axes = [(q, e, d["L"][q]) for q, e in core_levels]
product_lower = math.prod(a[2] for a in axes)
mixed = [m for p, m in core if len(d["factors"](m)) > 1]
weights = []
for m in mixed:
    fac = d["factors"](m)
    weights.append(math.prod(L if q not in fac else min(L, q ** (e - fac[q])) for q, e, L in axes))
assert len(rows) == 575 and len(steps) == 231 and len(core) == 48
assert product_lower == 494208 and sum(weights) == 493473
assert sum(s[2] for s in steps) + len(core) == len(rows)
assert all(k < q for q, e, k in steps)

def lean_list(values, width=8):
    items = ["(" + ", ".join(map(str, v)) + ")" if isinstance(v, tuple) else str(v) for v in values]
    return "[" + ",\n   ".join(", ".join(items[i:i+width]) for i in range(0, len(items), width)) + "]"

source = '''prelude
import Init.Classical
import Init.Omega
import Init.Data.List.Count
import Init.Data.List.Range
import Init.Data.List.Nat
import Init.Data.Nat.Mod

/-! Exact multiplicity-preserving peeling certificate for the displayed 575-row
table, from sess-20261208-1450-91c7b2. This module verifies the finite schedule,
positive digit budgets and core arithmetic. The interpretation of every row as
a minimal multiplicative order, the arbitrary-residue CRT/core assembly and the
registered Sun conjecture are separate obligations, not asserted here. -/
namespace SunPeelingCertificateA639

abbrev Row := Nat × Nat
abbrev Level := Nat × Nat
abbrev Step := Nat × Nat × Nat
abbrev Axis := Nat × Nat × Nat

def rows : List Row := __ROWS__

def initialLevels : List Level := __INITIAL__

def steps : List Step := __STEPS__

def coreRows : List Row := __CORE__

def coreLevels : List Level := __CORELEVELS__

def axes : List Axis := __AXES__

def period : Nat := __PERIOD__

def survivorLowerBound : Nat := __BOUND__

def levelAt (q : Nat) (levels : List Level) : Nat :=
  levels.foldl (fun current row => if row.1 == q then row.2 else current) 0

def containsDigit (s : Step) (row : Row) : Bool :=
  row.2 % (s.1 ^ s.2.1) == 0

def remainingRows (r : List Row) (s : Step) : List Row :=
  r.filter (fun row => !(containsDigit s row))

def remainingLevels (levels : List Level) (s : Step) : List Level :=
  if s.2.1 == 1 then levels.filter (fun row => row.1 != s.1)
  else levels.map (fun row => if row.1 == s.1 then (row.1, s.2.1 - 1) else row)

/-- The list filter preserves the multiplicity of every uncharged constraint. -/
def checkPeeling (r : List Row) (levels : List Level) : List Step → Bool
  | [] => (r == coreRows) && (levels == coreLevels)
  | s :: tail =>
    decide (1 < s.1) && decide (0 < s.2.1) &&
    (levelAt s.1 levels == s.2.1) &&
    (r.countP (containsDigit s) == s.2.2) && decide (s.2.2 < s.1) &&
    checkPeeling (remainingRows r s) (remainingLevels levels s) tail

def levelProduct (levels : List Level) : Nat :=
  (levels.map (fun row => row.1 ^ row.2)).prod

def pureFor (axis : Axis) (row : Row) : Bool :=
  (axis.1 ^ axis.2.1) % row.2 == 0

def axisLoss (axis : Axis) : Nat :=
  ((coreRows.filter (pureFor axis)).map (fun row => (axis.1 ^ axis.2.1) / row.2)).sum

def isPure (row : Row) : Bool := axes.any (fun axis => pureFor axis row)

def exponentAt (q m : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 => if m % (q ^ (e + 1)) == 0 then e + 1 else exponentAt q m e

/-- Numerator of a coordinate capacity ratio with the positive lower bound as denominator. -/
def axisWeight (m : Nat) (axis : Axis) : Nat :=
  if m % axis.1 == 0 then
    min axis.2.2 (axis.1 ^ (axis.2.1 - exponentAt axis.1 m axis.2.1))
  else axis.2.2

def mixedWeight (row : Row) : Nat := (axes.map (axisWeight row.2)).prod

def coreProduct : Nat := (axes.map (fun axis => axis.2.2)).prod

def mixedBudget : Nat := ((coreRows.filter (fun row => !(isPure row))).map mixedWeight).sum

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem peeling_verified : checkPeeling rows initialLevels steps = true := by
  decide +kernel

theorem table_sizes : rows.length = 575 ∧ steps.length = 231 ∧ coreRows.length = 48 := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem digit_budgets :
    steps.all (fun s => decide (1 < s.1) && decide (0 < s.2.1) && decide (s.2.2 < s.1)) = true := by
  decide +kernel

theorem every_digit_has_spare (s : Step) (hs : s ∈ steps) :
    1 < s.1 ∧ 0 < s.2.1 ∧ s.2.2 < s.1 := by
  have h := List.all_eq_true.mp digit_budgets s hs
  have hleft := (Bool.and_eq_true_iff.mp h).1
  have hright := (Bool.and_eq_true_iff.mp h).2
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hleft).1,
    of_decide_eq_true (Bool.and_eq_true_iff.mp hleft).2,
    of_decide_eq_true hright⟩

set_option maxRecDepth 20000 in
theorem exact_charge_total :
    (steps.map (fun s => s.2.2)).sum + coreRows.length = rows.length := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem exact_period : levelProduct initialLevels = period := by
  decide +kernel

theorem core_period : levelProduct coreLevels = 2027025 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem all_table_moduli_divide :
    rows.all (fun row => decide (1 < row.2) && (period % row.2 == 0)) = true := by
  decide +kernel

theorem core_moduli_divide :
    coreRows.all (fun row => decide (1 < row.2) && (2027025 % row.2 == 0)) = true := by
  decide +kernel

theorem exact_axis_lower_bounds :
    axes.all (fun a => decide (0 < a.2.2) &&
      (a.2.2 + axisLoss a == a.1 ^ a.2.1)) = true := by
  decide +kernel

theorem core_budget_identity : mixedBudget + 735 = coreProduct ∧ coreProduct = 494208 := by
  decide +kernel

theorem core_budget_strict : mixedBudget < coreProduct := by
  have h := core_budget_identity
  omega

set_option maxRecDepth 20000 in
theorem exact_restoration_factor :
    735 * (steps.map (fun s => s.1 - s.2.2)).prod = survivorLowerBound := by
  decide +kernel

theorem positive_bound : 0 < survivorLowerBound ∧ survivorLowerBound ≤ period := by
  decide +kernel

end SunPeelingCertificateA639
'''
replacements = {
    "__ROWS__": lean_list(rows), "__INITIAL__": lean_list(initial),
    "__STEPS__": lean_list(steps), "__CORE__": lean_list(core),
    "__CORELEVELS__": lean_list(core_levels), "__AXES__": lean_list(axes),
    "__PERIOD__": str(d["M"]), "__BOUND__": str(d["R"]),
}
for key, value in replacements.items():
    source = source.replace(key, value)
(ROOT / "SunPeelingCertificateA639.lean").write_text(source)
meta = {
    "session": "sess-20261210-0037-a639", "original_author": "sess-20261208-1450-91c7b2",
    "original_generator_git_blob": "c9171b6f8cd0c13a7a6f6c4de1103168f0214fa7",
    "original_generator_sha256": hashlib.sha256((ROOT / "original-verify.py").read_bytes()).hexdigest(),
    "generated_source_sha256": hashlib.sha256(source.encode()).hexdigest(),
    "rows": len(rows), "peeled_digits": len(steps), "charged_constraints": sum(s[2] for s in steps),
    "core_constraints": len(core), "core_levels": core_levels, "axes": axes,
    "core_product": product_lower, "mixed_budget": sum(weights), "core_slack": 735,
    "period": str(d["M"]), "survivor_lower_bound": str(d["R"]),
    "source_scope": "Exact finite schedule and arithmetic. Row-order semantics and CRT/core assembly remain separate.",
}
(ROOT / "generation.json").write_text(json.dumps(meta, indent=2) + "\n")
print(json.dumps({k: meta[k] for k in ("generated_source_sha256", "rows", "peeled_digits", "charged_constraints", "core_constraints", "core_product", "mixed_budget", "core_slack")}, indent=2))
