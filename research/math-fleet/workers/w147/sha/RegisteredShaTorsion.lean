import OMAStatements.S_wp_birch_and_swinnerton_dyer_conjecture
import BSDResearch.FiniteCocycleOrbit
import Mathlib.FieldTheory.Galois.Profinite

open scoped Classical
open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

namespace BSDResearch

noncomputable section

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

theorem representative_annihilator (c : locallyTrivialCocycles E) :
    0 < Nat.card (Set.range c.val) ∧
      ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ,
        Nat.card (Set.range c.val) • c.val σ = Affine.Point.map (W' := E) σ.toAlgHom P - P := by
  let : CompactSpace (Field.absoluteGaloisGroup K) := by
    change CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    infer_instance
  have hloc : IsLocallyConstant c.val := IsLocallyConstant.iff_isOpen_fiber.mpr c.property.1
  exact finiteRange_annihilator (fun σ => Affine.Point.map (W' := E) σ.toAlgHom)
    c.val c.property.2.1 hloc.range_finite

/-- The pointwise scaling and completion witnesses follow the construction in
@carterleffen's BSD/ShaTorsion library, used upstream in #142982 by @tugayabdulla. -/
omit [NumberField K] in
theorem locallyTrivial_nsmul
    (c : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)))
    (V : Type*) [Field V] [Algebra K V] (n : ℕ) (h : locallyTrivial E c V) :
    locallyTrivial E (fun σ => n • c σ) V := by
  intro j
  obtain ⟨P, hP⟩ := h j
  refine ⟨n • P, ?_⟩
  intro τ σ hτσ
  rw [map_nsmul, hP τ σ hτσ, nsmul_sub, map_nsmul]

def scaleRepresentative (n : ℕ) (c : locallyTrivialCocycles E) : locallyTrivialCocycles E := by
  refine ⟨fun σ => n • c.val σ, ?_, ?_, ?_, ?_⟩
  · have lc : IsLocallyConstant c.val := IsLocallyConstant.iff_isOpen_fiber.mpr c.property.1
    exact IsLocallyConstant.iff_isOpen_fiber.mp (lc.comp (fun P => n • P))
  · intro σ τ
    simpa only [nsmul_add, map_nsmul] using
      congrArg (fun P => n • P) (c.property.2.1 σ τ)
  · exact fun v => locallyTrivial_nsmul E c.val _ n (c.property.2.2.1 v)
  · exact fun v => locallyTrivial_nsmul E c.val _ n (c.property.2.2.2 v)

def zeroRepresentative : locallyTrivialCocycles E := by
  refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩
  · exact IsLocallyConstant.iff_isOpen_fiber.mp (IsLocallyConstant.const 0)
  · intro σ τ
    simp
  · intro v j
    exact ⟨0, fun τ σ _ => by simp⟩
  · intro v j
    exact ⟨0, fun τ σ _ => by simp⟩

def zeroClass : sha E := Quot.mk _ (zeroRepresentative E)

/-- The endomorphism given on representatives by multiplication by n. -/
def scaleClass (n : ℕ) : sha E → sha E :=
  Quot.lift (fun c => Quot.mk _ (scaleRepresentative E n c)) (by
    intro c d h
    apply Quot.sound
    obtain ⟨P, hP⟩ := h
    refine ⟨n • P, ?_⟩
    intro σ
    change n • c.val σ - n • d.val σ = _
    rw [← nsmul_sub, hP, nsmul_sub, map_nsmul])

/-- Every class in the precise quotient used by the WP statement has a
positive integral annihilator. No bound on the number of classes is assumed. -/
theorem sha_class_has_positive_annihilator (x : sha E) :
    ∃ n : ℕ, 0 < n ∧ scaleClass E n x = zeroClass E := by
  refine Quot.inductionOn x ?_
  intro c
  obtain ⟨hpos, P, hP⟩ := representative_annihilator E c
  refine ⟨Nat.card (Set.range c.val), hpos, Quot.sound ?_⟩
  refine ⟨P, ?_⟩
  intro σ
  change Nat.card (Set.range c.val) • c.val σ - 0 = _
  simpa using hP σ

end

end BSDResearch

#print axioms BSDResearch.sha_class_has_positive_annihilator
