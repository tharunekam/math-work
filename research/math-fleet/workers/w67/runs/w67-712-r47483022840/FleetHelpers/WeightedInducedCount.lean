import Mathlib.Tactic

namespace FleetHelpers.WeightedInducedCount
open Finset
variable {E W : Type*} [DecidableEq E] [DecidableEq W]

/-- Weighted double counting for an arbitrary finite list of subgraph
windows. Each actual edge receives at least the specified coverage. -/
theorem bound (edges : Finset E) (windows : Finset W) (inside : W→Finset E)
    (weight capacity : W→ℕ) (coverage : ℕ)
    (localBound : ∀ w∈windows,(edges.filter (fun e=>e∈inside w)).card≤capacity w)
    (covered : ∀ e∈edges,coverage≤∑ w∈windows,if e∈inside w then weight w else 0) :
    coverage*edges.card≤∑ w∈windows,weight w*capacity w := by
  classical
  calc
    coverage*edges.card = ∑ _e∈edges,coverage := by simp [Nat.mul_comm]
    _ ≤ ∑ e∈edges,∑ w∈windows,if e∈inside w then weight w else 0 :=
      sum_le_sum (fun e he=>covered e he)
    _ = ∑ w∈windows,∑ e∈edges,if e∈inside w then weight w else 0 := sum_comm
    _ = ∑ w∈windows,weight w*(edges.filter (fun e=>e∈inside w)).card := by
      apply sum_congr rfl
      intro w hw
      calc
        (∑ e∈edges,if e∈inside w then weight w else 0) =
            ∑ _e∈edges.filter (fun e=>e∈inside w),weight w := by rw [sum_filter]
        _ = _ := by simp [Nat.mul_comm]
    _ ≤ ∑ w∈windows,weight w*capacity w :=
      sum_le_sum (fun w hw=>Nat.mul_le_mul_left _ (localBound w hw))

/-- Integer rounding after the rational combination has been cleared of
denominators. -/
theorem round (edges : Finset E) (windows : Finset W) (inside : W→Finset E)
    (weight capacity : W→ℕ) (coverage target : ℕ)
    (localBound : ∀ w∈windows,(edges.filter (fun e=>e∈inside w)).card≤capacity w)
    (covered : ∀ e∈edges,coverage≤∑ w∈windows,if e∈inside w then weight w else 0)
    (budget : (∑ w∈windows,weight w*capacity w)<coverage*(target+1)) :
    edges.card≤target := by
  have h := bound edges windows inside weight capacity coverage localBound covered
  by_contra! bad
  have impossible := Nat.mul_le_mul_left coverage (show target+1≤edges.card by omega)
  omega

end FleetHelpers.WeightedInducedCount
