import ResidualInertia
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Polynomial.GaussLemma

open Polynomial

namespace BealCM

/-- The integral generator of the real multiplication field Q(sqrt(5)). -/
noncomputable def goldenPolynomial (R : Type*) [CommRing R] : R[X] := X^2-X-1

private theorem golden_monic (R : Type*) [CommRing R] [Nontrivial R] :
    (goldenPolynomial R).Monic := by unfold goldenPolynomial; monicity!

private theorem golden_degree (R : Type*) [CommRing R] [Nontrivial R] :
    (goldenPolynomial R).natDegree=2 := by unfold goldenPolynomial; compute_degree!

/-- For primes exceeding five, every simple root of the RM order polynomial
over the residue field lifts to a root of the p-adic integers. -/
theorem golden_split_lift {p : ℕ} [Fact (Nat.Prime p)] (hp : 5<p) (z : ZMod p)
    (hz : z^2-z-1=0) : ∃ x : ℤ_[p], PadicInt.toZMod x=z ∧
      goldenPolynomial ℤ_[p]=(X-C x)*(X-C (1-x)) ∧ x≠1-x := by
  let red := PadicInt.toZMod (p := p)
  obtain ⟨x₀,hx₀⟩ := ZMod.ringHom_surjective red z
  have h5 : (5:ZMod p)≠0 := fun h => (Nat.not_le_of_lt hp)
    (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 5 p).mp h))
  have hder : 2*z-1≠0 := by
    have hs : (2*z-1)^2=5 := by linear_combination 4*hz
    intro h
    rw [h,zero_pow (by decide)] at hs
    exact h5 hs.symm
  let G := goldenPolynomial ℤ_[p]
  let J := IsLocalRing.maximalIdeal ℤ_[p]
  have hroot : G.eval x₀∈J := by
    change G.eval x₀∈IsLocalRing.maximalIdeal _
    rw [← PadicInt.ker_toZMod,RingHom.mem_ker]
    simpa [G,goldenPolynomial,← hx₀,red] using hz
  have hunit : IsUnit (G.derivative.eval x₀) := by
    by_contra h
    obtain ⟨w,hw⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
    have hh := congrArg red hw
    apply hder
    simpa [G,goldenPolynomial,red,← hx₀] using hh
  obtain ⟨x,hx,hx₁⟩ := HenselianRing.is_henselian (I := J)
    G (golden_monic _) x₀ hroot (hunit.map (Ideal.Quotient.mk J))
  have hxred : red x=z := by
    change x-x₀∈IsLocalRing.maximalIdeal _ at hx₁
    rw [← PadicInt.ker_toZMod,RingHom.mem_ker,map_sub,sub_eq_zero] at hx₁
    exact hx₁.trans hx₀
  have hg : x^2-x-1=0 := by simpa [G,goldenPolynomial,IsRoot] using hx
  have hpoly := congrArg (C : ℤ_[p] → ℤ_[p][X]) hg
  simp only [map_sub,map_pow,map_one,map_zero] at hpoly
  refine ⟨x,hxred,?_,?_⟩
  · simp only [goldenPolynomial,map_sub,map_one]
    linear_combination hpoly
  · intro he
    have e : z=1-z := by simpa [hxred] using congrArg red he
    apply hder
    linear_combination e

/-- If the golden polynomial has no residual root, it is irreducible over
both coefficient fields; adjoining its root has degree two in both cases. -/
theorem golden_inert_degrees {p : ℕ} [Fact (Nat.Prime p)]
    (hn : ∀ z : ZMod p, z^2-z-1≠0) :
    Irreducible (goldenPolynomial (ZMod p)) ∧ Irreducible (goldenPolynomial ℚ_[p]) ∧
    Module.finrank (ZMod p) (AdjoinRoot (goldenPolynomial (ZMod p)))=2 ∧
    Module.finrank ℚ_[p] (AdjoinRoot (goldenPolynomial ℚ_[p]))=2 := by
  have hred : Irreducible (goldenPolynomial (ZMod p)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [golden_degree]; decide
    · simpa [goldenPolynomial,IsRoot] using hn
  have hR : Irreducible (goldenPolynomial ℤ_[p]) :=
    Polynomial.Monic.irreducible_of_irreducible_map (PadicInt.toZMod (p := p))
      _ (golden_monic _) (by simpa [goldenPolynomial] using hred)
  have hK := ((golden_monic ℤ_[p]).isPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := ℚ_[p])).mp hR
  have hd (k : Type*) [Field k] : Module.finrank k (AdjoinRoot (goldenPolynomial k))=2 := by
    rw [(AdjoinRoot.powerBasis' (golden_monic k)).finrank]
    exact golden_degree k
  exact ⟨hred,by simpa [goldenPolynomial] using hK,hd _,hd _⟩

/-- Restriction of scalars recovers the same fixed dimension over the
coefficient fields when the two degrees agree. In the split case both degrees
are one, and in the inert case the preceding lemma supplies the two twos. -/
theorem equal_dimensions_of_equal_scalar_degrees {K₀ K k₀ k V W : Type*}
    [Field K₀] [Field K] [Field k₀] [Field k] [Algebra K₀ K] [Algebra k₀ k]
    [FiniteDimensional K₀ K] [FiniteDimensional k₀ k]
    [AddCommGroup V] [Module K V] [Module K₀ V] [IsScalarTower K₀ K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module k W] [Module k₀ W] [IsScalarTower k₀ k W] [FiniteDimensional k W]
    (hdeg : Module.finrank K₀ K=Module.finrank k₀ k)
    (hunderlying : Module.finrank K₀ V=Module.finrank k₀ W) :
    Module.finrank K V=Module.finrank k W := by
  apply Nat.eq_of_mul_eq_mul_left (show 0<Module.finrank K₀ K from Module.finrank_pos)
  calc
    Module.finrank K₀ K*Module.finrank K V = Module.finrank K₀ V := Module.finrank_mul_finrank K₀ K V
    _ = Module.finrank k₀ W := hunderlying
    _ = Module.finrank K₀ K * Module.finrank k W := by rw [hdeg,Module.finrank_mul_finrank]

#print axioms golden_split_lift
#print axioms golden_inert_degrees
#print axioms equal_dimensions_of_equal_scalar_degrees
end BealCM
