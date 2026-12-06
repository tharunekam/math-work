import ArbitraryAlgebraicProfile
import IntegralCoordinateProfile

namespace Erdos132.AnchoredIntegralProfile

open IntegralCoordinateProfile

/-- Realize an arbitrary finite ordered squared-distance profile by algebraic
integer coordinates. No restriction on the original coordinates is assumed. -/
theorem realize_integral {V : Type*} [Fintype V] (P : V → Fin 2 → ℝ) :
    ∃ Q : V → Fin 2 → ℝ,
      (∀ i k, IsIntegral ℤ (Q i k)) ∧
      (∀ i j k l, (IntegralCoordinateProfile.sq Q i j < IntegralCoordinateProfile.sq Q k l ↔ IntegralCoordinateProfile.sq P i j < IntegralCoordinateProfile.sq P k l) ∧
        (IntegralCoordinateProfile.sq Q i j = IntegralCoordinateProfile.sq Q k l ↔ IntegralCoordinateProfile.sq P i j = IntegralCoordinateProfile.sq P k l)) ∧
      (∀ i j, IntegralCoordinateProfile.sq Q i j = 0 ↔ IntegralCoordinateProfile.sq P i j = 0) ∧
      (Function.Injective P → Function.Injective Q) := by
  obtain ⟨A,hA,hprof,hzero,hinj⟩ := ArbitraryAlgebraicProfile.realize P
  obtain ⟨Q,hQ,hprofQ,hzeroQ,hinjQ⟩ := integral_profile A hA
  refine ⟨Q,hQ,?_,?_,fun h => hinjQ (hinj h)⟩
  · intro i j k l
    have hh : (IntegralCoordinateProfile.sq A i j < IntegralCoordinateProfile.sq A k l ↔ IntegralCoordinateProfile.sq P i j < IntegralCoordinateProfile.sq P k l) ∧
        (IntegralCoordinateProfile.sq A i j = IntegralCoordinateProfile.sq A k l ↔ IntegralCoordinateProfile.sq P i j = IntegralCoordinateProfile.sq P k l) := hprof i j k l
    exact ⟨(hprofQ i j k l).1.trans hh.1,(hprofQ i j k l).2.trans hh.2⟩
  · intro i j
    have hh : IntegralCoordinateProfile.sq A i j = 0 ↔ IntegralCoordinateProfile.sq P i j = 0 := hzero i j
    exact (hzeroQ i j).trans hh

/-- Translation by the selected site is an exact isometry of squared lengths,
and subtraction preserves integrality of the coordinates. -/
theorem translate_to_origin {V : Type*} (Q : V → Fin 2 → ℝ) (a : V)
    (hQ : ∀ i k, IsIntegral ℤ (Q i k)) :
    ∃ Z : V → Fin 2 → ℝ,
      (∀ k, Z a k = 0) ∧
      (∀ i k, IsIntegral ℤ (Z i k)) ∧
      (∀ i j, IntegralCoordinateProfile.sq Z i j = IntegralCoordinateProfile.sq Q i j) ∧
      (Function.Injective Q → Function.Injective Z) := by
  let Z : V → Fin 2 → ℝ := fun i k => Q i k - Q a k
  refine ⟨Z,?_,fun i k => (hQ i k).sub (hQ a k),?_,?_⟩
  · intro k
    simp [Z]
  · intro i j
    unfold IntegralCoordinateProfile.sq
    dsimp [Z]
    ring
  · intro h i j he
    apply h
    funext k
    have hk := congrFun he k
    change Q i k - Q a k = Q j k - Q a k at hk
    linarith

/-- An arbitrary finite configuration with a distinguished index has an
algebraic-integer realization rooted at the origin, with algebraic-integer
squared distances and exactly its original ordered distance profile. -/
theorem realize_at_origin {V : Type*} [Fintype V]
    (P : V → Fin 2 → ℝ) (a : V) :
    ∃ Z : V → Fin 2 → ℝ,
      (∀ k, Z a k = 0) ∧
      (∀ i k, IsIntegral ℤ (Z i k)) ∧
      (∀ i j, IsIntegral ℤ (IntegralCoordinateProfile.sq Z i j)) ∧
      (∀ i j k l, (IntegralCoordinateProfile.sq Z i j < IntegralCoordinateProfile.sq Z k l ↔ IntegralCoordinateProfile.sq P i j < IntegralCoordinateProfile.sq P k l) ∧
        (IntegralCoordinateProfile.sq Z i j = IntegralCoordinateProfile.sq Z k l ↔ IntegralCoordinateProfile.sq P i j = IntegralCoordinateProfile.sq P k l)) ∧
      (∀ i j, IntegralCoordinateProfile.sq Z i j = 0 ↔ IntegralCoordinateProfile.sq P i j = 0) ∧
      (Function.Injective P → Function.Injective Z) := by
  obtain ⟨Q,hQ,hprof,hzero,hinj⟩ := realize_integral P
  obtain ⟨Z,hZ,hInt,hIso,hInj⟩ := translate_to_origin Q a hQ
  refine ⟨Z,hZ,hInt,fun i j => integral_sq Z hInt i j,?_,?_,
    fun h => hInj (hinj h)⟩
  · intro i j k l
    simpa only [hIso] using hprof i j k l
  · intro i j
    simpa only [hIso] using hzero i j


/-- An integral plane configuration can be rooted at a and rotated and
scaled without division so that b lies on the positive horizontal axis.
The squared-distance multiplier is the original squared anchor length. -/
theorem align_integral_pair {V : Type*} (Q : V → Fin 2 → ℝ) (a b : V)
    (hQ : ∀ i k, IsIntegral ℤ (Q i k)) (hne : Q a ≠ Q b) :
    ∃ Z : V → Fin 2 → ℝ, ∃ s : ℝ,
      0 < s ∧ (∀ k, Z a k = 0) ∧ Z b 0 = s ∧ Z b 1 = 0 ∧
      (∀ i k, IsIntegral ℤ (Z i k)) ∧
      (∀ i j, IntegralCoordinateProfile.sq Z i j =
        s * IntegralCoordinateProfile.sq Q i j) ∧
      (Function.Injective Q → Function.Injective Z) := by
  let dx : ℝ := Q b 0 - Q a 0
  let dy : ℝ := Q b 1 - Q a 1
  let s : ℝ := dx^2 + dy^2
  have hs : 0 < s := by
    by_contra! hn
    have hx : dx = 0 := by
      by_contra hx
      have hp := sq_pos_of_ne_zero hx
      dsimp [s] at hn
      nlinarith [sq_nonneg dy]
    have hy : dy = 0 := by
      by_contra hy
      have hp := sq_pos_of_ne_zero hy
      dsimp [s] at hn
      nlinarith [sq_nonneg dx]
    apply hne
    funext k
    fin_cases k
    · exact (sub_eq_zero.mp hx).symm
    · exact (sub_eq_zero.mp hy).symm
  let Z : V → Fin 2 → ℝ := fun i k =>
    if k = 0 then dx * (Q i 0 - Q a 0) + dy * (Q i 1 - Q a 1)
    else dx * (Q i 1 - Q a 1) - dy * (Q i 0 - Q a 0)
  have hdx : IsIntegral ℤ dx := (hQ b 0).sub (hQ a 0)
  have hdy : IsIntegral ℤ dy := (hQ b 1).sub (hQ a 1)
  have hZ (i j : V) : IntegralCoordinateProfile.sq Z i j =
      s * IntegralCoordinateProfile.sq Q i j := by
    simp [IntegralCoordinateProfile.sq, Z, s] <;> ring
  refine ⟨Z,s,hs,?_,?_,?_,?_,hZ,?_⟩
  · intro k
    simp [Z]
  · simp [Z,s,dx,dy]
    ring
  · simp [Z,dx,dy]
    ring
  · intro i k
    fin_cases k
    · simpa [Z] using
        (hdx.mul ((hQ i 0).sub (hQ a 0))).add
          (hdy.mul ((hQ i 1).sub (hQ a 1)))
    · simpa [Z] using
        (hdx.mul ((hQ i 1).sub (hQ a 1))).sub
          (hdy.mul ((hQ i 0).sub (hQ a 0)))
  · intro h i j hij
    apply h
    have hz : IntegralCoordinateProfile.sq Z i j = 0 := by
      simp [IntegralCoordinateProfile.sq,hij]
    have hq : IntegralCoordinateProfile.sq Q i j = 0 :=
      (mul_eq_zero.mp ((hZ i j).symm.trans hz)).resolve_left (ne_of_gt hs)
    unfold IntegralCoordinateProfile.sq at hq
    have h0 : Q i 0 = Q j 0 := by
      by_contra hn
      have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
      nlinarith [sq_nonneg (Q i 1 - Q j 1)]
    have h1 : Q i 1 = Q j 1 := by
      by_contra hn
      have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
      nlinarith [sq_nonneg (Q i 0 - Q j 0)]
    funext k
    fin_cases k <;> assumption

/-- Every injective real planar configuration admits an algebraic-integer
realization with two prescribed distinct sites on the horizontal axis,
preserving all strict comparisons, equalities, and zero squared lengths. -/
theorem realize_aligned {V : Type*} [Fintype V]
    (P : V → Fin 2 → ℝ) (hP : Function.Injective P) (a b : V) (hab : a ≠ b) :
    ∃ Z : V → Fin 2 → ℝ,
      Function.Injective Z ∧ (∀ k, Z a k = 0) ∧ 0 < Z b 0 ∧ Z b 1 = 0 ∧
      (∀ i k, IsIntegral ℤ (Z i k)) ∧
      (∀ i j, IsIntegral ℤ (IntegralCoordinateProfile.sq Z i j)) ∧
      (∀ i j k l,
        (IntegralCoordinateProfile.sq Z i j < IntegralCoordinateProfile.sq Z k l ↔
          IntegralCoordinateProfile.sq P i j < IntegralCoordinateProfile.sq P k l) ∧
        (IntegralCoordinateProfile.sq Z i j = IntegralCoordinateProfile.sq Z k l ↔
          IntegralCoordinateProfile.sq P i j = IntegralCoordinateProfile.sq P k l)) ∧
      (∀ i j, IntegralCoordinateProfile.sq Z i j = 0 ↔
        IntegralCoordinateProfile.sq P i j = 0) := by
  obtain ⟨Q,hQ,hprof,hzero,hinj⟩ := realize_integral P
  have hQi : Function.Injective Q := hinj hP
  obtain ⟨Z,s,hs,ha,hb0,hb1,hInt,hscale,hInj⟩ :=
    align_integral_pair Q a b hQ (fun he => hab (hQi he))
  refine ⟨Z,hInj hQi,ha,(hb0.symm ▸ hs),hb1,hInt,
    fun i j => integral_sq Z hInt i j,?_,?_⟩
  · intro i j k l
    rw [hscale i j,hscale k l]
    refine ⟨(positive_scale_lt_iff hs _ _).trans (hprof i j k l).1,?_⟩
    exact Iff.trans
      ⟨mul_left_cancel₀ (ne_of_gt hs),fun h => congrArg (fun t : ℝ => s*t) h⟩
      (hprof i j k l).2
  · intro i j
    rw [hscale i j,mul_eq_zero]
    simpa [ne_of_gt hs] using hzero i j

end Erdos132.AnchoredIntegralProfile

#print axioms Erdos132.AnchoredIntegralProfile.realize_integral
#print axioms Erdos132.AnchoredIntegralProfile.translate_to_origin
#print axioms Erdos132.AnchoredIntegralProfile.realize_at_origin

#print axioms Erdos132.AnchoredIntegralProfile.align_integral_pair
#print axioms Erdos132.AnchoredIntegralProfile.realize_aligned
