import PriorShaKernel
import OMAStatements.S_wp_birch_and_swinnerton_dyer_conjecture

/-!
Transfer the finite kernel from the explicitly descended quotient embedded in PR #171492 to
the public WP statement. The representative operations below agree with W147's
RegisteredShaTorsion module. All quotient types and operations in the concluding statement
refer to the untouched registered module or the literal cocycle operations defined here.
-/

open scoped Classical
open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

namespace W147PrimeKernel

noncomputable section

variable {K : Type} [Field K] [NumberField K] (E : Affine K)

/-- The pointwise scaling and completion witnesses follow the construction in
@carterleffen's BSD/ShaTorsion library, used upstream in #142982 by @tugayabdulla. -/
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
      congrArg (fun P : Affine.Point (E⁄(AlgebraicClosure K)) => n • P) (c.property.2.1 σ τ)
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


theorem raw_type_eq_registered : OMA_B6_Core.W147Export.RawSha K E = sha E := rfl

theorem raw_zero_eq_registered : OMA_B6_Core.W147Export.rawZero E = zeroClass E := rfl

theorem raw_scale_eq_registered (p : ℕ) (x : sha E) :
    OMA_B6_Core.W147Export.rawScale E p x = scaleClass E p x := by
  refine Quot.inductionOn x ?_
  intro c
  rfl

/-- Finiteness of the actual registered prime kernel, for a number field in Type 0. -/
theorem finite_prime_kernel [E.IsElliptic] (p : ℕ) (hp : p.Prime) :
    Finite {x : sha E // scaleClass E p x = zeroClass E} := by
  letI : Finite {x : OMA_B6_Core.W147Export.RawSha K E //
      OMA_B6_Core.W147Export.rawScale E p x = OMA_B6_Core.W147Export.rawZero E} :=
    OMA_B6_Core.W147Export.primeKernel K E p hp
  let f : {x : sha E // scaleClass E p x = zeroClass E} →
      {x : OMA_B6_Core.W147Export.RawSha K E //
        OMA_B6_Core.W147Export.rawScale E p x = OMA_B6_Core.W147Export.rawZero E} :=
    fun x ↦ ⟨x.val, (raw_scale_eq_registered E p x.val).trans
      (x.property.trans (raw_zero_eq_registered E).symm)⟩
  apply Finite.of_injective f
  intro a b h
  exact Subtype.ext (congrArg Subtype.val h)

end

end W147PrimeKernel

#print axioms W147PrimeKernel.raw_type_eq_registered
#print axioms W147PrimeKernel.raw_zero_eq_registered
#print axioms W147PrimeKernel.raw_scale_eq_registered
#print axioms W147PrimeKernel.finite_prime_kernel
