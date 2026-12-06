import FourOutcomes

/-! Integer realizations of convex order types. At abscissa i, put a lower
vertex at -i(d-i) or an upper vertex at i(d-i), where d=n-1. For every
ordered triple the determinant has the sign prescribed by the middle vertex.
The margin is at least (b-a)(c-b)(c-a), and all ordinates obey 4|y|≤d². -/

namespace E107Geometry

def arcHeight (d x : ℤ) : ℤ := x*(d-x)

def orientZ (a b c A B C : ℤ) : ℤ := (b-a)*(C-A) - (B-A)*(c-a)

theorem lower_arc_margin {d a b c A C : ℤ} (ab : a≤b) (bc : b≤c)
    (ha : -arcHeight d a ≤ A) (hc : -arcHeight d c ≤ C) :
    (b-a)*(c-b)*(c-a) ≤ orientZ a b c A (-arcHeight d b) C := by
  have p := mul_nonneg (sub_nonneg.mpr bc) (sub_nonneg.mpr ha)
  have q := mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr hc)
  dsimp only [orientZ,arcHeight] at *
  nlinarith only [p,q]

theorem upper_arc_margin {d a b c A C : ℤ} (ab : a≤b) (bc : b≤c)
    (ha : A ≤ arcHeight d a) (hc : C ≤ arcHeight d c) :
    orientZ a b c A (arcHeight d b) C ≤ -((b-a)*(c-b)*(c-a)) := by
  have p := mul_nonneg (sub_nonneg.mpr bc) (sub_nonneg.mpr ha)
  have q := mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr hc)
  dsimp only [orientZ,arcHeight] at *
  nlinarith only [p,q]

def arcOrdinate {n : ℕ} (word : Fin n → Bool) (i : Fin n) : ℤ :=
  if word i then -arcHeight ((n:ℤ)-1) i.val else arcHeight ((n:ℤ)-1) i.val

theorem arc_ordinate_bounds {n : ℕ} (word : Fin n → Bool) (i : Fin n) :
    -arcHeight ((n:ℤ)-1) i.val ≤ arcOrdinate word i ∧
      arcOrdinate word i ≤ arcHeight ((n:ℤ)-1) i.val ∧
      4*|arcOrdinate word i| ≤ ((n:ℤ)-1)^2 := by
  have li := i.isLt
  have nonnegative : 0 ≤ arcHeight ((n:ℤ)-1) i.val :=
    mul_nonneg (Int.natCast_nonneg i.val) (by omega)
  have envelope : 4*arcHeight ((n:ℤ)-1) i.val ≤ ((n:ℤ)-1)^2 := by
    unfold arcHeight
    nlinarith only [sq_nonneg (((n:ℤ)-1)-2*(i.val:ℤ))]
  have between : -arcHeight ((n:ℤ)-1) i.val ≤ arcHeight ((n:ℤ)-1) i.val := by omega
  cases h : word i <;> simp [arcOrdinate,h,abs_of_nonneg nonnegative,between,envelope]

theorem integer_realization_of_middle_word {n : ℕ} (word : Fin n → Bool) (a b c : Fin n)
    (ab : a < b) (bc : b < c) :
    let delta := orientZ a.val b.val c.val (arcOrdinate word a) (arcOrdinate word b) (arcOrdinate word c)
    delta ≠ 0 ∧ word b = decide (0 < delta) := by
  dsimp only
  have abZ : (a.val:ℤ) < b.val := by exact_mod_cast (show a.val < b.val from ab)
  have bcZ : (b.val:ℤ) < c.val := by exact_mod_cast (show b.val < c.val from bc)
  have gap : 0 < ((b.val:ℤ)-a.val)*((c.val:ℤ)-b.val)*((c.val:ℤ)-a.val) :=
    mul_pos (mul_pos (sub_pos.mpr abZ) (sub_pos.mpr bcZ)) (sub_pos.mpr (abZ.trans bcZ))
  have ha := arc_ordinate_bounds word a
  have hc := arc_ordinate_bounds word c
  cases bit : word b with
  | false =>
    have cap := upper_arc_margin abZ.le bcZ.le ha.2.1 hc.2.1
    have mid : arcOrdinate word b = arcHeight ((n:ℤ)-1) b.val := by simp [arcOrdinate,bit]
    rw [mid]
    have sign := cap.trans_lt (neg_lt_zero.mpr gap)
    exact ⟨sign.ne, by simp [not_lt.mpr sign.le]⟩
  | true =>
    have cap := lower_arc_margin abZ.le bcZ.le ha.1 hc.1
    have mid : arcOrdinate word b = -arcHeight ((n:ℤ)-1) b.val := by simp [arcOrdinate,bit]
    rw [mid]
    have sign := gap.trans_le cap
    exact ⟨sign.ne', by simp [sign]⟩

theorem bounded_integer_realization_of_convex_order {n : ℕ} {g : Coloring n}
    {S : Finset (Fin n)} (nonempty : S.Nonempty) (order : ConvexOrder g S) :
    ∃ y : Fin n → ℤ, (∀ i, 4*|y i| ≤ ((n:ℤ)-1)^2) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
        let D := orientZ a.val b.val c.val (y a) (y b) (y c)
        D ≠ 0 ∧ g a b c = decide (0 < D) := by
  let lo := S.min' nonempty
  let hi := S.max' nonempty
  let word (b : Fin n) := g lo b hi
  have middle := middle_of_convex_order order (S.min'_mem nonempty) (S.max'_mem nonempty)
    (fun i h => ⟨S.min'_le i h,S.le_max' i h⟩)
  refine ⟨arcOrdinate word,fun i => (arc_ordinate_bounds word i).2.2,?_⟩
  intro a ha b hb c hc ab bc
  have actual := integer_realization_of_middle_word word a b c ab bc
  exact ⟨actual.1, (middle a ha b hb c hc ab bc).trans actual.2⟩

end E107Geometry

#print axioms E107Geometry.lower_arc_margin
#print axioms E107Geometry.upper_arc_margin
#print axioms E107Geometry.arc_ordinate_bounds
#print axioms E107Geometry.integer_realization_of_middle_word
#print axioms E107Geometry.bounded_integer_realization_of_convex_order
