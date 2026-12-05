import BSDResearch.RegisteredSplittingDegree

/-! The prior Kummer module below, originally by @carterleffen and reproduced in the
accepted NumberField weak-BSD proof by @tugayabdulla, is included under Apache-2.0
(https://www.apache.org/licenses/LICENSE-2.0).
Canonical source: lefttosolve2/open-math-agents at 0fc25ebec133404b0ba28ea80a6abadb7f1953ee,
proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R3.H2.lean,
Git blob d8afd4733c9f9fa7007ea839ca81d89d5f9716a1, marked block BSD/ShaKummer.lean.
Only the namespace has been qualified. Its shiftCocycle subtracts one global coboundary
and preserves the witnesses of local triviality. The splitting-degree theorems following
the attributed block apply this published construction to the registered period. -/

section

/- # Two-torsion representatives for locally trivial Galois cohomology -/

namespace BSDResearch.CarterleffenKummer
noncomputable section
open WeierstrassCurve NumberField
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

omit [NumberField K] in
private theorem coordinate_locallyConstant (x : AlgebraicClosure K) :
    IsLocallyConstant (fun σ : Gal(AlgebraicClosure K/K) ↦ σ x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := stabilizer_isOpen_of_isIntegral (K := K) x
  have hc : Continuous (fun τ : Gal(AlgebraicClosure K/K) ↦ σ⁻¹ * τ) := continuous_const.mul continuous_id
  have h := (ho.preimage hc).mem_nhds (x := σ) (by simp)
  filter_upwards [h] with τ ht
  change ((σ⁻¹ * τ) x) = x at ht
  simpa using congrArg σ ht

omit [NumberField K] in
theorem geometricOrbit_locallyConstant (P : Affine.Point (E⁄(AlgebraicClosure K))) :
    IsLocallyConstant (fun σ : Field.absoluteGaloisGroup K ↦ Affine.Point.map (W' := E) σ.toAlgHom P) := by
  cases P with
  | zero => exact IsLocallyConstant.const _
  | some x y h =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(coordinate_locallyConstant x).eventually_eq σ,(coordinate_locallyConstant y).eventually_eq σ] with τ hx hy
    simp only [Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨hx,hy⟩

private theorem shift_local (c : locallyTrivialCocycles E) (Q : Affine.Point (E⁄(AlgebraicClosure K)))
    (V : Type*) [Field V] [Algebra K V] (hc : locallyTrivial E c.val V) :
    locallyTrivial E (fun σ ↦ c.val σ - (Affine.Point.map (W' := E) σ.toAlgHom Q - Q)) V := by
  intro j
  obtain ⟨P,hP⟩ := hc j
  refine ⟨P - Affine.Point.map (W' := E) j Q,fun τ σ h ↦ ?_⟩
  have he : j.comp σ.toAlgHom = (τ.restrictScalars K).toAlgHom.comp j := AlgHom.ext fun x ↦ (h x).symm
  simp only [map_sub,hP τ σ h,Affine.Point.map_map,he]
  abel

/-- Subtract a global coboundary, transporting the witnesses at every place. -/
def shiftCocycle (c : locallyTrivialCocycles E) (Q : Affine.Point (E⁄(AlgebraicClosure K))) :
    locallyTrivialCocycles E := by
  refine ⟨fun σ ↦ c.val σ - (Affine.Point.map (W' := E) σ.toAlgHom Q - Q), ?_, ?_, ?_, ?_⟩
  · exact ((IsLocallyConstant.iff_isOpen_fiber.mpr c.property.1).comp₂
      (geometricOrbit_locallyConstant Q) (fun a b ↦ a - (b-Q))).isOpen_fiber
  · intro σ τ
    simp only [c.property.2.1,map_sub,Affine.Point.map_map]
    change _ - (Affine.Point.map (W' := E) (σ.toAlgHom.comp τ.toAlgHom) Q - Q) = _
    abel
  · exact fun v ↦ shift_local c Q _ (c.property.2.2.1 v)
  · exact fun v ↦ shift_local c Q _ (c.property.2.2.2 v)

end
end BSDResearch.CarterleffenKummer

end
open scoped Classical
open WeierstrassCurve
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

namespace BSDResearch

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

/-- If the restriction of a registered representative is a coboundary over a finite Galois
field, the period of the class divides the degree of that field. -/
theorem shaPeriod_dvd_degree_of_principal_restriction (c : locallyTrivialCocycles E)
    (F : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K F] [IsGalois K F]
    (h : ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ : Field.absoluteGaloisGroup K,
      σ ∈ F.fixingSubgroup → c.val σ = pointAction E σ P - P) :
    shaPeriod E (Quot.mk _ c) ∣ Module.finrank K F := by
  obtain ⟨P, hP⟩ := h
  let d := CarterleffenKummer.shiftCocycle c P
  have heq : (Quot.mk _ c : sha E) = Quot.mk _ d := by
    apply Quot.sound
    refine ⟨P, fun σ => ?_⟩
    change c.val σ - (c.val σ - (pointAction E σ P - P)) = pointAction E σ P - P
    abel
  apply shaPeriod_dvd_degree_of_equivalent_split E c d heq F
  intro σ hσ
  change c.val σ - (pointAction E σ P - P) = 0
  exact sub_eq_zero.mpr (hP σ hσ)

/-- A class which splits over two finite Galois fields of coprime degrees is already zero. -/
theorem sha_eq_zero_of_coprime_splitting_degrees (c : locallyTrivialCocycles E)
    (F L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K F] [IsGalois K F]
    [FiniteDimensional K L] [IsGalois K L] (hc : Nat.Coprime (Module.finrank K F) (Module.finrank K L))
    (hF : ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ : Field.absoluteGaloisGroup K,
      σ ∈ F.fixingSubgroup → c.val σ = pointAction E σ P - P)
    (hL : ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ : Field.absoluteGaloisGroup K,
      σ ∈ L.fixingSubgroup → c.val σ = pointAction E σ P - P) :
    (Quot.mk _ c : sha E) = zeroClass E := by
  have hd := Nat.dvd_gcd (shaPeriod_dvd_degree_of_principal_restriction E c F hF)
    (shaPeriod_dvd_degree_of_principal_restriction E c L hL)
  rw [hc.gcd_eq_one] at hd
  exact (shaPeriod_eq_one_iff E _).mp (Nat.dvd_one.mp hd)

end BSDResearch

#print axioms BSDResearch.shaPeriod_dvd_degree_of_principal_restriction
#print axioms BSDResearch.sha_eq_zero_of_coprime_splitting_degrees
