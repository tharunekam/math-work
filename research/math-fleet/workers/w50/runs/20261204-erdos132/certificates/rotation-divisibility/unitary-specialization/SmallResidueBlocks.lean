import SpecializedReciprocals
import IntegralDiameter

namespace Erdos132.SmallResidueBlocks

open Finset SpecializedReciprocals

/-- A singular inverse-displacement chart still injects each individual
block into its residue field. -/
theorem block_capacity {ι k : Type*} [Field k] [Fintype k]
    (s : Data ι k) (base : ι) (B : Finset ι)
    (member : ∀ i ∈ B, s.sameBlock i base) : B.card ≤ Fintype.card k := by
  classical
  have bound : B.card ≤ (univ : Finset k).card := by
    apply card_le_card_of_injOn (s.coordinate base) (fun _ _ => mem_univ _)
    intro i hi j hj eq
    exact s.coordinate_injective (member i hi) (member j hj) eq
  simpa using bound

theorem equilateral_equation {z : ℂ} (left : ‖z‖=1) (right : ‖1-z‖=1) :
    z^2-z+1=0 := by
  obtain ⟨x,y⟩ := IntegralDiameter.equilateral left right
  apply Complex.ext
  · simp only [pow_two,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.one_re,Complex.zero_re]
    nlinarith [x,y]
  · simp only [pow_two,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.one_im,Complex.zero_im]
    rw [x]
    ring

theorem fifth_roots : ∀ u : ZMod 5, u^2-u+1≠0 := by decide

/-- The rotation of an equilateral triangle cannot occur in a complex ring
having a residue specialization to the prime field of order five. -/
theorem no_equilateral (R : Subring ℂ) (h : R →+* ZMod 5)
    (q : R) (left : ‖(q:ℂ)‖=1) (right : ‖1-(q:ℂ)‖=1) : False := by
  have rel : q^2-q+1=0 := by apply Subtype.ext; exact equilateral_equation left right
  exact fifth_roots (h q) (by simpa only [map_add,map_sub,map_pow,map_one,map_zero] using congrArg h rel)

/-- An abundance surplus in a disjoint sum must occur in one local block. -/
theorem excess_block {ι : Type*} (B : Finset ι) (edges sites : ι → ℕ)
    (more : ∑ i ∈ B, sites i < ∑ i ∈ B, edges i) : ∃ i ∈ B, sites i < edges i := by
  by_contra! small
  exact (not_lt_of_ge (sum_le_sum small)) more

/-- At most one active label can exceed n pairs if the whole internal
budget is at most 2n. -/
theorem two_abundant_impossible {n a b : ℕ} (budget : a+b ≤ 2*n)
    (ha : n < a) (hb : n < b) : False := by omega

#print axioms block_capacity
#print axioms equilateral_equation
#print axioms fifth_roots
#print axioms no_equilateral
#print axioms excess_block
#print axioms two_abundant_impossible

end Erdos132.SmallResidueBlocks
