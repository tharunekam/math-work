import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A finite radial-direction incidence budget

The counting observation is attributed to Left to Solve site note 759244 for
Erdős Problem 104. An incidence `(c, p)` with `p - c ∈ D` is encoded by
`(p, p - c) ∈ P × D`; cancellation recovers `c` from its code.

These lemmas concern a finite set of allowed displacement vectors. They are
research helpers for the full problem and do not assert its asymptotic bound.
-/

namespace W15DirectionBudget

open scoped BigOperators

variable {α : Type*} [AddGroup α] [DecidableEq α]

/-- The total number of incidences using displacements from `D` is at most
`P.card * D.card`. No restriction on the finite set of centers is required. -/
theorem radial_incidence_sum_le (P C D : Finset α) :
    (∑ c ∈ C, (P.filter fun p => p - c ∈ D).card) ≤ P.card * D.card := by
  classical
  let I : Finset (Σ _ : α, α) := C.sigma fun c => P.filter fun p => p - c ∈ D
  have hcard : I.card ≤ (P.product D).card := by
    apply Finset.card_le_card_of_injOn
      (fun x : (Σ _ : α, α) => (x.2, x.2 - x.1))
    · intro x hx
      obtain ⟨_, hpx⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hpx
      exact Finset.mem_product.mpr ⟨hp, hd⟩
    · intro x _ y _ hxy
      rcases x with ⟨c, p⟩
      rcases y with ⟨c', p'⟩
      have hp : p = p' := congrArg Prod.fst hxy
      have hd : p - c = p' - c' := congrArg Prod.snd hxy
      have hc : c = c' := sub_right_inj.mp (hp ▸ hd)
      cases hp
      cases hc
      rfl
  have htotal : I.card ≤ P.card * D.card :=
    hcard.trans_eq (Finset.card_product P D)
  simpa only [I, Finset.card_sigma] using htotal

/-- If every center has at least `k` admissible incidences, the number of
centers consumes at least `k` units of the point-displacement budget. -/
theorem radial_direction_budget (P C D : Finset α) (k : ℕ)
    (hdegree : ∀ c ∈ C, k ≤ (P.filter fun p => p - c ∈ D).card) :
    k * C.card ≤ P.card * D.card := by
  calc
    k * C.card = ∑ _c ∈ C, k := by simp [Nat.mul_comm]
    _ ≤ ∑ c ∈ C, (P.filter fun p => p - c ∈ D).card := Finset.sum_le_sum hdegree
    _ ≤ P.card * D.card := radial_incidence_sum_le P C D

/-- The three-incidence specialization used for circles containing at least
three selected points, once their displacement vectors lie in `D`. -/
theorem three_mul_card_le_point_direction_budget (P C D : Finset α)
    (hdegree : ∀ c ∈ C, 3 ≤ (P.filter fun p => p - c ∈ D).card) :
    3 * C.card ≤ P.card * D.card :=
  radial_direction_budget P C D 3 hdegree

end W15DirectionBudget

#print axioms W15DirectionBudget.radial_incidence_sum_le
#print axioms W15DirectionBudget.radial_direction_budget
#print axioms W15DirectionBudget.three_mul_card_le_point_direction_budget
