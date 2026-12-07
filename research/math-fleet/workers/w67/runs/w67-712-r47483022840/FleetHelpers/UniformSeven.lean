prelude
import Init.Core
import Init.Data.List.Basic
import Init.Data.List.Range
import Init.Data.Nat.Lemmas
import Init.Omega

namespace FleetHelpers.UniformSeven

/-- The B vertex pointing to the given A vertex. -/
def groupOf (a : Nat) : Nat :=
  if a < 4 then 0 else if a < 9 then 1 else if a < 14 then 2 else
  if a < 19 then 3 else if a < 25 then 4 else if a < 31 then 5 else 6

def selected (i a j : Nat) : Prop := groupOf a = i ∧ i < j

theorem selected_is_path {i a j : Nat} (h : selected i a j) :
    groupOf a = i ∧ groupOf a ≠ j := by
  exact ⟨h.1, fun he => (Nat.ne_of_lt h.2) (h.1.symm.trans he)⟩

theorem covers_square {i j a c : Nat} (ha : groupOf a = i) (hc : groupOf c = j)
    (hne : i ≠ j) : selected i a j ∨ selected j c i := by
  by_cases h : i < j
  · exact Or.inl ⟨ha, h⟩
  · exact Or.inr ⟨hc, by omega⟩

def cells (i : Nat) : Nat := ((List.range 37).filter (fun a => groupOf a == i)).length

def deficits : Nat :=
  37 * 3 * (19 - 18)^2 +
  ((List.range 7).map (fun i => 3 * (19 - 3 * cells i)^2)).foldl (· + ·) 0

def missing : Nat :=
  ((List.range 7).map (fun i => 27 * cells i * (6 - i))).foldl (· + ·) 0

theorem cell_sizes : (List.range 7).map cells = [4,5,5,5,6,6,6] := by decide +kernel
theorem totals : deficits = 411 ∧ missing = 2754 := by decide +kernel
theorem uniform_failure : 3 * deficits + 2 * missing = 6741 ∧
    3 * deficits + 2 * missing < 19^3 := by decide +kernel

end FleetHelpers.UniformSeven
