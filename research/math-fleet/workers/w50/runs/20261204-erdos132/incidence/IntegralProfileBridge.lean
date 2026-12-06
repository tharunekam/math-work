import CoefficientProfile

namespace Erdos132.IntegralProfileBridge

open Polynomial
noncomputable section

/-- Lift the defining equation, common coordinate denominator, all numerator
polynomials and all equality witnesses with ONE nonzero scalar. The degree-two
distance identities then descend to the coefficient ring without localization. -/
theorem lift_profile {R K V : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Fintype V]
    (f H : K[X]) (N : V × Fin 2 → K[X])
    (r : (V × V) → (V × V) → Prop)
    (hr : ∀ e e', r e e' → f ∣ CoefficientProfile.dsq N e - CoefficientProfile.dsq N e') :
    ∃ d : R, ∃ F B : R[X], ∃ M : V × Fin 2 → R[X],
      algebraMap R K d ≠ 0 ∧
      F.map (algebraMap R K) = C (algebraMap R K d) * f ∧
      B.map (algebraMap R K) = C (algebraMap R K d) * H ∧
      (∀ i, (M i).map (algebraMap R K) = C (algebraMap R K d) * N i) ∧
      (∀ e e', r e e' → F ∣ CoefficientProfile.dsq M e - CoefficientProfile.dsq M e') := by
  classical
  have hw : ∀ e e', ∃ q : K[X], r e e' →
      CoefficientProfile.dsq N e - CoefficientProfile.dsq N e' = f * q := by
    intro e e'
    by_cases h : r e e'
    · obtain ⟨q,hq⟩ := hr e e' h
      exact ⟨q,fun _ => hq⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose q hq using hw
  let J := Bool ⊕ ((V × Fin 2) ⊕ ((V × V) × (V × V)))
  let p : J → K[X] := Sum.elim (fun b => if b then f else H)
    (Sum.elim N (fun e => q e.1 e.2))
  obtain ⟨d,L,hd,hL⟩ := CoefficientProfile.lift_family (R := R) p
  let F := L (Sum.inl true)
  let B := L (Sum.inl false)
  let M (i : V × Fin 2) := L (Sum.inr (Sum.inl i))
  have hf : F.map (algebraMap R K) = C (algebraMap R K d) * f := by
    simpa [F,p] using hL (Sum.inl true)
  have hb : B.map (algebraMap R K) = C (algebraMap R K d) * H := by
    simpa [B,p] using hL (Sum.inl false)
  have hm (i : V × Fin 2) :
      (M i).map (algebraMap R K) = C (algebraMap R K d) * N i := by
    simpa [M,p] using hL (Sum.inr (Sum.inl i))
  refine ⟨d,F,B,M,hd,hf,hb,hm,?_⟩
  intro e e' he
  let Q := L (Sum.inr (Sum.inr (e,e')))
  have hQ : Q.map (algebraMap R K) = C (algebraMap R K d) * q e e' := by
    simpa [Q,p] using hL (Sum.inr (Sum.inr (e,e')))
  exact ⟨Q,CoefficientProfile.lift_square_relation d N M f (q e e') F Q
    hm hf hQ e e' (hq e e' he)⟩

end
end Erdos132.IntegralProfileBridge

#print axioms Erdos132.IntegralProfileBridge.lift_profile
