import FleetHelpers.CliqueFaces
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The average number of bad extensions, divided by choose(s,r−1), decreases along full faces. -/

namespace FleetHelpers.CliqueRecursion

open Finset FleetHelpers.CliqueDegrees FleetHelpers.CliqueFaces

theorem opposite_counts {α : Type*} (W : Finset α) (a b : α → ℕ) (C : ℕ)
    (total : ∀ x ∈ W, a x + b x = C) :
    W.card*(∑ x ∈ W, a x*b x) ≤ (∑ x ∈ W, a x)*(∑ x ∈ W, b x) := by
  let A := ∑ x ∈ W, a x
  let B := ∑ x ∈ W, b x
  let Q := ∑ x ∈ W, (a x)^2
  let P := ∑ x ∈ W, a x*b x
  have cs : A^2 ≤ W.card*Q := by
    simpa [A,Q] using sum_mul_sq_le_sq_mul_sq W (fun _ => (1 : ℕ)) a
  have totals : A+B = W.card*C := by
    dsimp [A,B]
    rw [← sum_add_distrib,sum_congr rfl total]
    simp
  have weighted : P+Q = A*C := by
    dsimp [P,Q,A]
    rw [← sum_add_distrib,sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [← total x hx]
    ring
  change W.card*P ≤ A*B
  have l := congrArg (fun z : ℕ => W.card*z) weighted
  have h := congrArg (fun z : ℕ => A*z) totals
  dsimp only at l h
  nlinarith only [cs,l,h]

variable {V : Type*} [Fintype V] [DecidableEq V]

def count (H : Finset (Finset V)) (r t : ℕ) := (cliques H r t).card

def failed (H : Finset (Finset V)) (r t : ℕ) :=
  ∑ S ∈ cliques H r t, (no H r S).card

noncomputable def average (H : Finset (Finset V)) (r t : ℕ) : ℝ :=
  (failed H r t : ℝ)/(count H r t : ℝ)

theorem cross (H : Finset (Finset V)) (r t : ℕ) :
    ((t+2-r)*failed H r (t+1))*count H r t ≤
      ((t+1)*failed H r t)*count H r (t+1) := by
  have cov := opposite_counts (cliques H r t) (fun T => (yes H r T).card)
    (fun T => (no H r T).card) (Fintype.card V-t) (fun T ht => by
      simpa only [(mem_cliques.mp ht).1] using degree_partition H r T)
  rw [count_extensions] at cov
  calc
    _ = (cliques H r t).card*((t+2-r)*failed H r (t+1)) := Nat.mul_comm _ _
    _ ≤ (cliques H r t).card*(∑ T ∈ cliques H r t, (yes H r T).card*(no H r T).card) :=
      Nat.mul_le_mul_left _ (weighted_failure H r t)
    _ ≤ ((t+1)*(cliques H r (t+1)).card)*failed H r t := cov
    _ = _ := by unfold count; ac_rfl

theorem adjacent {H : Finset (Finset V)} {r t : ℕ} (left : 0 < count H r t)
    (right : 0 < count H r (t+1)) :
    ((t+2-r : ℕ) : ℝ) * average H r (t+1) ≤ ((t+1 : ℕ) : ℝ) * average H r t := by
  have lp : 0 < (count H r t : ℝ) := Nat.cast_pos.mpr left
  have rp : 0 < (count H r (t+1) : ℝ) := Nat.cast_pos.mpr right
  simp only [average,← mul_div_assoc]
  apply (div_le_div_iff₀ rp lp).mpr
  exact_mod_cast cross H r t

end FleetHelpers.CliqueRecursion
