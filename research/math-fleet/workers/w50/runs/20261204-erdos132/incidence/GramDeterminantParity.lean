import IntrinsicGramAnchors
import RationalOddSquareClass

namespace Erdos132.IntrinsicGramAnchors

open Erdos132.PlanarGram

def gramDeterminant (a b c : ℚ) : ℚ := a*b-((a+b-c)/2)^2

theorem discriminant_eq_four_gram (a b c : ℚ) :
    discriminant a b c = 4*gramDeterminant a b c := by
  unfold discriminant gramDeterminant
  ring

theorem odd_discriminant_iff (a b c : ℚ) :
    Odd (padicValRat 2 (discriminant a b c)) ↔ Odd (padicValRat 2 (gramDeterminant a b c)) := by
  rw [discriminant_eq_four_gram]
  by_cases h : gramDeterminant a b c = 0
  · simp [h]
  · have val4 : padicValRat 2 (4 : ℚ) = 2 := by
      rw [show (4 : ℚ) = 2^2 by norm_num, padicValRat.pow]
      have v : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1<2)
      rw [v]
      norm_num
    rw [padicValRat.mul (by norm_num : (4 : ℚ) ≠ 0) h, val4]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k-1, by omega⟩
    · rintro ⟨k,hk⟩
      exact ⟨k+1, by omega⟩

def rationalForm (delta : ℚ) (p q : ℚ × ℚ) : ℚ :=
  (p.1-q.1)^2 + delta*(p.2-q.2)^2

def orientedArea (p q r : ℚ × ℚ) : ℚ :=
  (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)

theorem rational_area (D : ℚ) (p q r : ℚ × ℚ) :
    discriminant (rationalForm D q p) (rationalForm D r p) (rationalForm D q r) =
      4*D*(orientedArea p q r)^2 := by
  unfold discriminant rationalForm orientedArea
  ring

private theorem homogeneous (s a b c : ℚ) :
    discriminant (s*a) (s*b) (s*c) = s^2*discriminant a b c := by
  unfold discriminant
  ring

/-- Each Gram discriminant in a rational binary metric has the same rational
square class as its second diagonal coefficient, whenever it is nonzero. -/
theorem square_class_of_coordinates (D s : ℚ) (ns : s ≠ 0)
    (p q r : ℚ × ℚ) (a b c : ℚ) (ha : rationalForm D q p = s*a)
    (hb : rationalForm D r p = s*b) (hc : rationalForm D q r = s*c) :
    discriminant a b c = D*(2*orientedArea p q r/s)^2 := by
  have area := rational_area D p q r
  rw [ha,hb,hc,homogeneous] at area
  field_simp [ns]
  linear_combination area

private theorem rational_table_model (A : Finset Plane) (o u v : Plane)
    (ho : o ∈ A) (hu : u ∈ A) (hv : v ∈ A) (L : ℝ) (pos : 0 < L) (q : Plane → Plane → ℚ)
    (table : ∀ x ∈ A, ∀ y ∈ A, L*(q x y : ℝ) = sqDist x y) :
    ∃ site : Plane → ℚ × ℚ, ∀ x ∈ A, ∀ y ∈ A,
      rationalForm (discriminant (q u o) (q v o) (q u v)) (site x) (site y) =
      (4*q u o*discriminant (q u o) (q v o) (q u v))*q x y := by
  obtain ⟨site,m⟩ := table_model A o u v ho hu hv L pos q table
  refine ⟨site, ?_⟩
  intro x hx y hy
  apply Rat.cast_injective (α := ℝ)
  unfold rationalForm
  push_cast
  rw [m x hx y hy]
  have metric : (dist x y)^2 = L*(q x y : ℝ) := (table x hx y hy).symm
  rw [metric]
  field_simp

/-- The discriminant computed from any second anchor triple is the first
triple's discriminant times a rational square, even when the first frame
has no rational Cartesian coordinates in the original plane. -/
theorem change_of_anchors (A : Finset Plane) (o u v p r t : Plane)
    (ho : o ∈ A) (hu : u ∈ A) (hv : v ∈ A) (hp : p ∈ A) (hr : r ∈ A) (ht : t ∈ A)
    (L : ℝ) (pos : 0 < L) (q : Plane → Plane → ℚ)
    (table : ∀ x ∈ A, ∀ y ∈ A, L*(q x y : ℝ) = sqDist x y)
    (area : discriminant (q u o) (q v o) (q u v) ≠ 0) :
    ∃ z : ℚ, discriminant (q r p) (q t p) (q r t) =
        discriminant (q u o) (q v o) (q u v)*z^2 := by
  let D := discriminant (q u o) (q v o) (q u v)
  have ou : q u o ≠ 0 := by
    intro z
    have e := table u hu o ho
    rw [z,Rat.cast_zero,mul_zero] at e
    have same : u = o := dist_eq_zero.mp ((sq_eq_zero_iff.mp e.symm))
    subst u
    have eq : q v o = q o v := by
      apply Rat.cast_injective (α := ℝ)
      apply mul_left_cancel₀ pos.ne'
      rw [table v hv o ho, table o ho v hv]
      simp only [sqDist, dist_comm v o]
    apply area
    simp [discriminant,z,eq]
  let s := 4*q u o*D
  have ns : s ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ou) area
  obtain ⟨site, f⟩ := rational_table_model A o u v ho hu hv L pos q table
  refine ⟨2*orientedArea (site p) (site r) (site t)/s, ?_⟩
  exact square_class_of_coordinates D s ns _ _ _ _ _ _ (f r hr p hp) (f t ht p hp) (f r hr t ht)

theorem valuation_parity_of_square {x y z : ℚ} (nx : x ≠ 0) (ny : y ≠ 0) (change : y = x*z^2) :
    Odd (padicValRat 2 y) ↔ Odd (padicValRat 2 x) := by
  have nz : z ≠ 0 := by
    rintro rfl
    simp [change] at ny
  rw [change, padicValRat.mul nx (pow_ne_zero _ nz), padicValRat.pow]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k-padicValRat 2 z, by omega⟩
  · rintro ⟨k,hk⟩
    exact ⟨k+padicValRat 2 z, by omega⟩

end Erdos132.IntrinsicGramAnchors

#print axioms Erdos132.IntrinsicGramAnchors.odd_discriminant_iff
#print axioms Erdos132.IntrinsicGramAnchors.square_class_of_coordinates
#print axioms Erdos132.IntrinsicGramAnchors.change_of_anchors
#print axioms Erdos132.IntrinsicGramAnchors.valuation_parity_of_square
