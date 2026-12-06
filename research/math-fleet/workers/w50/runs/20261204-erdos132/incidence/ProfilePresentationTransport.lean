import PrimitiveProfile
import IntegralProfileBridge
import ClearedProfileRealization

namespace Erdos132.ProfilePresentationTransport

open Polynomial
noncomputable section

/-- Evaluation commutes with the entire coefficient-field tower, including
the inclusion of the finite extension in the reals. -/
theorem value_map_tower {R K E X : Type*} [CommRing R] [Field K] [Field E]
    [Algebra R K] [Algebra K E]
    (ρ : X → R →+* ℝ) (a : X) (e : E →+* ℝ) (z : E)
    (compat : ∀ r, ρ a r = e (algebraMap K E (algebraMap R K r)))
    (p : R[X]) :
    ClearedProfileRealization.value ρ p (a,e z) =
      e (aeval z (p.map (algebraMap R K))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [ClearedProfileRealization.value, Polynomial.eval₂_add,
      Polynomial.map_add, map_add] at *
    rw [hp,hq]
  | monomial n r =>
    simp only [ClearedProfileRealization.value, Polynomial.eval₂_monomial,
      Polynomial.map_monomial, Polynomial.aeval_monomial, compat, map_mul, map_pow]

/-- This step joins the finite separable field presentation to the actual
specialization endpoint. Only the construction of the coefficient fraction
field and its evaluation maps remains outside this result. The common
coefficient scalar and common primitive-element denominator need not be
positive: their product is squared, and only its nonvanishing matters. -/
theorem realize_from_fraction_extension {R K E X T V : Type*}
    [CommRing R] [IsDomain R] [Field K] [Field E]
    [Algebra R K] [IsFractionRing R K] [Algebra K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [PseudoMetricSpace X] [Fintype V]
    (ρ : X → R →+* ℝ) (ψ : T → R →+* ℚ) (φ : T → X)
    (dense : DenseRange φ) (hρ : ∀ r, Continuous (fun x => ρ x r))
    (compat : ∀ t r, ρ (φ t) r = algebraMap ℚ ℝ (ψ t r))
    (a : X) (e : E →+* ℝ)
    (tower : ∀ r, ρ a r = e (algebraMap K E (algebraMap R K r)))
    (P : V × Fin 2 → E) :
    ∃ Q : V → Fin 2 → ℝ,
      (∀ i k, IsAlgebraic ℚ (Q i k)) ∧
      (∀ i j k l,
        (AlgebraicProfileReconstruction.sq Q i j <
          AlgebraicProfileReconstruction.sq Q k l ↔
          AlgebraicProfileReconstruction.sq (fun i k => e (P (i,k))) i j <
          AlgebraicProfileReconstruction.sq (fun i k => e (P (i,k))) k l) ∧
        (AlgebraicProfileReconstruction.sq Q i j =
          AlgebraicProfileReconstruction.sq Q k l ↔
          AlgebraicProfileReconstruction.sq (fun i k => e (P (i,k))) i j =
          AlgebraicProfileReconstruction.sq (fun i k => e (P (i,k))) k l)) ∧
      (∀ i j, AlgebraicProfileReconstruction.sq Q i j = 0 ↔
        AlgebraicProfileReconstruction.sq (fun i k => e (P (i,k))) i j = 0) ∧
      (Function.Injective (fun (i : V) (k : Fin 2) => e (P (i,k))) →
        Function.Injective Q) := by
  classical
  obtain ⟨z,H,N,hr,hs,hn,hN,hrel⟩ :=
    PrimitiveProfile.primitive_distance_profile (F := K) P
  let rel : (V × V) → (V × V) → Prop := fun u v =>
    PrimitiveProfile.sq P u.1 u.2 = PrimitiveProfile.sq P v.1 v.2
  have hrel' : ∀ u v, rel u v → minpoly K z ∣
      CoefficientProfile.dsq N u - CoefficientProfile.dsq N v := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    exact hrel i j k l h
  obtain ⟨d,F,B,M,hd,hF,hB,hM,hMrel⟩ :=
    IntegralProfileBridge.lift_profile (R := R) (minpoly K z) H N rel hrel'
  let t : ℝ := e (algebraMap K E (algebraMap R K d)) * e (aeval z H)
  have hdn : e (algebraMap K E (algebraMap R K d)) ≠ 0 := by
    intro h
    apply hd
    apply (algebraMap K E).injective
    apply e.injective
    simpa using h
  have hhn : e (aeval z H) ≠ 0 := by
    intro h
    apply hn
    apply e.injective
    simpa using h
  have ht : t ≠ 0 := mul_ne_zero hdn hhn
  have hrF : ClearedProfileRealization.value ρ F (a,e z) = 0 := by
    rw [value_map_tower ρ a e z tower F, hF]
    simp [hr]
  have hFD : F.derivative.map (algebraMap R K) =
      C (algebraMap R K d) * (minpoly K z).derivative := by
    rw [← Polynomial.derivative_map, hF, Polynomial.derivative_mul]
    simp
  have hsF : ClearedProfileRealization.value ρ F.derivative (a,e z) ≠ 0 := by
    rw [value_map_tower ρ a e z tower F.derivative, hFD]
    simp only [map_mul, Polynomial.aeval_C]
    apply mul_ne_zero hdn
    intro h
    apply hs
    apply e.injective
    simpa using h
  have valM (u : V × Fin 2) :
      ClearedProfileRealization.value ρ (M u) (a,e z) = t * e (P u) := by
    rw [value_map_tower ρ a e z tower (M u), hM u]
    simp only [map_mul, Polynomial.aeval_C, hN]
    dsimp [t]
    ring
  let P' : V → Fin 2 → ℝ := fun i k => e (P (i,k))
  have hscale (i j : V) : ClearedProfileRealization.value ρ
      (CoefficientProfile.dsq M (i,j)) (a,e z) =
      t^2 * AlgebraicProfileReconstruction.sq P' i j := by
    simp only [CoefficientProfile.dsq, ClearedProfileRealization.value,
      Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow]
    change
      (ClearedProfileRealization.value ρ (M (i,0)) (a,e z) -
       ClearedProfileRealization.value ρ (M (j,0)) (a,e z))^2 +
      (ClearedProfileRealization.value ρ (M (i,1)) (a,e z) -
       ClearedProfileRealization.value ρ (M (j,1)) (a,e z))^2 = _
    rw [valM, valM, valM, valM]
    unfold AlgebraicProfileReconstruction.sq P'
    ring
  have hsq (i j : V) : AlgebraicProfileReconstruction.sq P' i j =
      e (PrimitiveProfile.sq P i j) := by
    simp [AlgebraicProfileReconstruction.sq, PrimitiveProfile.sq, P',
      map_add, map_sub, map_pow]
  have hrelations (i j k l : V)
      (h : AlgebraicProfileReconstruction.sq P' i j =
        AlgebraicProfileReconstruction.sq P' k l) :
      F ∣ CoefficientProfile.dsq M (i,j) - CoefficientProfile.dsq M (k,l) := by
    apply hMrel (i,j) (k,l)
    change PrimitiveProfile.sq P i j = PrimitiveProfile.sq P k l
    apply e.injective
    exact (hsq i j).symm.trans (h.trans (hsq k l))
  exact ClearedProfileRealization.realize_cleared ρ ψ φ dense hρ compat
    P' a (e z) (t^2) (sq_pos_of_ne_zero ht) F M hrF hsF hscale hrelations

end
end Erdos132.ProfilePresentationTransport

#print axioms Erdos132.ProfilePresentationTransport.value_map_tower
#print axioms Erdos132.ProfilePresentationTransport.realize_from_fraction_extension
