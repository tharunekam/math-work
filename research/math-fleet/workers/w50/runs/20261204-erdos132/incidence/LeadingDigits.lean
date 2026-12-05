import LeadingNorm

namespace Erdos132.LeadingDigits

open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [CharP F 2] [LinearOrder F]

/-- The digits below k determine the parent in the residue tree.
Padding by zero gives one common codomain for all levels. -/
private def initial (digit : Nat → Plane → F) (k : Nat) (x : Plane) (i : Nat) : F :=
  if i < k then digit i x else 0

private theorem initial_iff (digit : Nat → Plane → F) (k : Nat) (x y : Plane) :
    initial digit k x = initial digit k y ↔ ∀ i < k, digit i x = digit i y := by
  constructor
  · intro eq i hi
    simpa only [initial, if_pos hi] using congrFun eq i
  · intro eq
    funext i
    by_cases hi : i < k
    · simp only [initial, if_pos hi, eq i hi]
    · simp only [initial, if_neg hi]

/-- A separating residue expansion proves the logarithmic rare-distance
bound if its first unequal digit is recovered from the normalized norm.
The alphabet may have arbitrarily large cardinality. -/
theorem card_le (A : Finset Plane) (rho : R →+* F) (two_ne : (2:R) ≠ 0)
    (score : ℝ → R) (digit : Nat → Plane → F)
    (separates : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ k, digit k x ≠ digit k y)
    (leading : ∀ x ∈ A, ∀ y ∈ A, ∀ k, (∀ i < k, digit i x = digit i y) →
      digit k x ≠ digit k y →
      LeadingNorm.HasLeading rho (score (dist x y)) k (digit k y - digit k x)) :
    A.card ≤ 2^(rareDistances A).card := by
  classical
  let T := Nat × {d : F // d ≠ 0}
  let valid (z : ℝ) (t : T) := LeadingNorm.HasLeading rho (score z) t.1 t.2.val
  let grade (z : ℝ) : T := if h : ∃ t, valid z t then h.choose else (0, ⟨1, one_ne_zero⟩)
  have identifies (z : ℝ) (t : T) (h : valid z t) : grade z = t := by
    have used : ∃ u, valid z u := ⟨t,h⟩
    have eq := LeadingNorm.unique rho two_ne used.choose.2.property t.2.property used.choose_spec h
    change (if h : ∃ u, valid z u then h.choose else (0, ⟨1, one_ne_zero⟩)) = t
    rw [dif_pos used]
    exact Prod.ext eq.1 (Subtype.ext eq.2)
  have two (d : F) : d+d=0 := by
    rw [← two_mul, show (2 : F) = 0 from CharP.cast_eq_zero F 2, zero_mul]
  apply ResidueMatching.card_le_of_leading_difference A grade
    (fun t => initial digit t.1) (fun t => digit t.1) (fun t => t.2.val)
    (fun t => t.2.property) two
  intro x hx y hy xy t
  constructor
  · intro same
    let existsK := separates x hx y hy xy
    let k := Nat.find existsK
    have diff : digit k x ≠ digit k y := Nat.find_spec existsK
    have prev (i : Nat) (hi : i < k) : digit i x = digit i y :=
      not_not.mp (Nat.find_min existsK hi)
    let u : T := (k, ⟨digit k y - digit k x, sub_ne_zero.mpr diff.symm⟩)
    have hu : valid (dist x y) u := leading x hx y hy k prev diff
    have eq : u = t := (identifies _ u hu).symm.trans same
    subst t
    refine ⟨(initial_iff digit k x y).2 prev, ?_⟩
    change digit k x + (digit k y - digit k x) = digit k y
    abel
  · rintro ⟨same, different⟩
    have diff : digit t.1 x ≠ digit t.1 y := by
      intro eq
      have zero : digit t.1 x + t.2.val = digit t.1 x + 0 := by
        simpa only [add_zero, eq] using different
      exact t.2.property (add_left_cancel zero)
    have val : digit t.1 y - digit t.1 x = t.2.val := by
      change digit t.1 x + t.2.val = digit t.1 y at different
      rw [← different]
      abel
    apply identifies
    change LeadingNorm.HasLeading rho (score (dist x y)) t.1 t.2.val
    rw [← val]
    exact leading x hx y hy t.1 ((initial_iff digit t.1 x y).1 same) diff

end Erdos132.LeadingDigits

#print axioms Erdos132.LeadingDigits.card_le
