import DyadicRare

namespace Erdos132.ResidueMatching

open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

/-- A fixed-point-free involution partitions any linearly ordered alphabet
into two-element classes. Each class has one lower and one upper digit. -/
theorem partner_iff {D : Type*} [LinearOrder D] (f : D → D)
    (invol : Function.Involutive f) (free : ∀ a, f a ≠ a) (x y : D) :
    f x = y ↔ min x (f x) = min y (f y) ∧ decide (x < f x) ≠ decide (y < f y) := by
  constructor
  · rintro rfl
    rw [invol]
    constructor
    · exact min_comm _ _
    · rcases lt_or_gt_of_ne (free x) with h | h
      · simp [h, not_lt_of_ge h.le]
      · simp [h, not_lt_of_ge h.le]
  · rintro ⟨same, different⟩
    rcases lt_or_gt_of_ne (free x) with hx | hx <;>
      rcases lt_or_gt_of_ne (free y) with hy | hy
    · simp [not_lt_of_ge hx.le, not_lt_of_ge hy.le] at different
    · simpa only [min_eq_right hx.le, min_eq_left hy.le] using same
    · have eq : x = f y := by
        simpa only [min_eq_left hx.le, min_eq_right hy.le] using same
      exact (congrArg f eq).trans (invol y)
    · simp [hx, hy] at different

/-- Each grade fixes a prefix and pairs its possible digits by an involution.
The size of the digit alphabet is unrestricted. -/
theorem card_le_of_involutions {T P D : Type*} [LinearOrder D] (A : Finset Plane)
    (grade : ℝ → T) (blockKey : T → Plane → P) (digit : T → Plane → D) (flip : T → D → D)
    (invol : ∀ t, Function.Involutive (flip t)) (free : ∀ t d, flip t d ≠ d)
    (model : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ t, grade (dist x y) = t ↔
      blockKey t x = blockKey t y ∧ flip t (digit t x) = digit t y) :
    A.card ≤ 2^(rareDistances A).card := by
  apply DyadicRare.card_le_two_pow_rare_of_bipartite_blocks A grade
    (fun t x => (blockKey t x, min (digit t x) (flip t (digit t x))))
    (fun t x => decide (digit t x < flip t (digit t x)))
  intro x hx y hy ne t
  rw [model x hx y hy ne t, partner_iff (flip t) (invol t) (free t)]
  change (_ ∧ _ ∧ _) ↔ (_, _) = (_, _) ∧ _
  rw [Prod.mk.injEq, and_assoc]

/-- For an additive residue alphabet of exponent two, a fixed nonzero
leading difference pairs each digit with exactly one other digit. The
chosen linear order is used only to orient each pair. -/
theorem card_le_of_leading_difference {T P D : Type*} [AddCommGroup D] [LinearOrder D]
    (A : Finset Plane) (grade : ℝ → T) (blockKey : T → Plane → P) (digit : T → Plane → D)
    (delta : T → D) (nonzero : ∀ t, delta t ≠ 0) (two : ∀ d : D, d+d=0)
    (model : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ t, grade (dist x y) = t ↔
      blockKey t x = blockKey t y ∧ digit t x + delta t = digit t y) :
    A.card ≤ 2^(rareDistances A).card := by
  apply card_le_of_involutions A grade blockKey digit (fun t x => x + delta t) _ _ model
  · intro t x
    exact (add_assoc x (delta t) (delta t)).trans (by rw [two, add_zero])
  · intro t x h
    exact nonzero t (add_left_cancel (show x + delta t = x + 0 by simpa only [add_zero] using h))

end Erdos132.ResidueMatching

#print axioms Erdos132.ResidueMatching.partner_iff
#print axioms Erdos132.ResidueMatching.card_le_of_involutions
#print axioms Erdos132.ResidueMatching.card_le_of_leading_difference
