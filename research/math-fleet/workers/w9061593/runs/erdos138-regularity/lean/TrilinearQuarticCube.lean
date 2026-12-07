import QuarticFrequencyCorners
import CyclicPolynomialTwist

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators ComplexConjugate

private theorem char_range_sum {p : ℕ} [NeZero p]
    (χ : AddChar (ZMod p) ℂ) (g : ℕ → ZMod p) (n : ℕ) :
    χ (∑ j∈range n,g j)=∏ j∈range n,χ (g j) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sum_range_succ,prod_range_succ,AddChar.map_add_eq_mul,ih]

noncomputable def quarticTwistedVertex {p : ℕ} [NeZero p] (f : ZMod p → ℝ)
    (c : ℕ → ZMod p) (j : ℕ) (t : ZMod p) : ℂ :=
  (f t:ℂ)*conj (ZMod.stdAddChar (quarticCornerNumerator c t j/24))

private theorem real_three_cube {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (u v w x : ZMod p) :
    (multiDerivative f ![u,v,w] x:ℂ) =
      ∏ j∈range 8, (f (x+quarticCornerShift u v w 0 j):ℂ) := by
  rw [← complex_mixed_real]
  change complexMixedDerivative [u,v,w] (fun t => (f t:ℂ)) x=_
  simp [complexMixedDerivative,Finset.prod_range_succ,quarticCornerShift,map_mul,
    Complex.conj_ofReal,add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm]

/-- Before averaging, any pair of physical locations supplies precisely
the sixteen fixed quartic vertex factors. This is the pointwise identity
needed when the physical average is restricted to a short translated interval. -/
set_option maxHeartbeats 2000000 in
theorem quartic_location_pair {p : ℕ} [Fact p.Prime]
    (good : (24:ZMod p)≠0) (c : ℕ → ZMod p) (f : ZMod p → ℝ) (u v w x y : ZMod p) :
    let σ := trilinearFrequency c u v w
    let g := fun t => (multiDerivative f ![u,v,w] t:ℂ)
    conj (AddChar.zmodAddEquiv σ y)*(conj (g x)*g (x+y)) =
      ∏ j∈range 16,quarticTwistedVertex f c j (x+quarticCornerShift u v w y j) := by
  classical
  intro σ g
  have products (x y : ZMod p) : conj (g x)*g (x+y) =
      ∏ j∈range 16, (f (x+quarticCornerShift u v w y j):ℂ) := by
    simp [g,real_three_cube,Finset.prod_range_succ,quarticCornerShift,map_mul,
      Complex.conj_ofReal,add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm]
  have phase (x y : ZMod p) :
      conj (AddChar.zmodAddEquiv σ y) =
        ∏ j∈range 16, conj (ZMod.stdAddChar
          (quarticCornerNumerator c (x+quarticCornerShift u v w y j) j/24)) := by
    rw [zmod_character_eq_standard,mul_comm σ y]
    have identity := congrArg (fun t : ZMod p => conj (ZMod.stdAddChar t))
      (quartic_frequency_corner_phases good c x u v w y)
    simpa only [char_range_sum,map_prod] using identity
  rw [products,phase]
  simp only [quarticTwistedVertex,Finset.prod_mul_distrib]
  exact mul_comm _ _

/-- The exact registered Fourier energy at a trilinear frequency is a
four-cube average with sixteen fixed quartic twists. Each vertex factor
depends only on the physical coordinate at that vertex. The equality
is pointwise in the first three directions, so it survives every box
restriction and every subsequent averaging over qualifying tuples. -/
set_option maxHeartbeats 2000000 in
theorem trilinear_energy_as_quartic_vertices {p : ℕ} [Fact p.Prime]
    (good : (24:ZMod p)≠0) (c : ℕ → ZMod p) (f : ZMod p → ℝ) (u v w : ZMod p) :
    (Complex.normSq (fourierCoeff (fun t => (multiDerivative f ![u,v,w] t:ℂ))
      (AddChar.zmodAddEquiv (trilinearFrequency c u v w))):ℂ) =
      𝔼 y : ZMod p, 𝔼 x : ZMod p,
        ∏ j∈range 16, quarticTwistedVertex f c j (x+quarticCornerShift u v w y j) := by
  classical
  let σ := trilinearFrequency c u v w
  let g := fun t => (multiDerivative f ![u,v,w] t:ℂ)
  change (Complex.normSq (fourierCoeff g (AddChar.zmodAddEquiv σ)):ℂ)=_
  rw [← fourierCoeff_correlation_normSq]
  unfold fourierCoeff complexCorrelation
  simp_rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro y _
  apply Finset.expect_congr rfl
  intro x _
  exact quartic_location_pair good c f u v w x y

end E138Regularity.Higher
