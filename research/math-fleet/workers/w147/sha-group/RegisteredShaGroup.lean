import BSDResearch.RegisteredShaTorsion
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Tactic.Abel

open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

namespace BSDResearch.RegisteredShaGroup

noncomputable section

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

private abbrev Cochain := Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K))

private theorem local_add {f g : Cochain E} (V : Type*) [Field V] [Algebra K V]
    (hf : locallyTrivial E f V) (hg : locallyTrivial E g V) : locallyTrivial E (f+g) V := by
  intro j
  obtain ⟨P,hP⟩ := hf j
  obtain ⟨Q,hQ⟩ := hg j
  refine ⟨P+Q, fun τ σ h => ?_⟩
  simp only [Pi.add_apply, map_add, hP τ σ h, hQ τ σ h]
  abel

private theorem local_neg {f : Cochain E} (V : Type*) [Field V] [Algebra K V]
    (hf : locallyTrivial E f V) : locallyTrivial E (-f) V := by
  intro j
  obtain ⟨P,hP⟩ := hf j
  refine ⟨-P, fun τ σ h => ?_⟩
  simp only [Pi.neg_apply, map_neg, hP τ σ h]
  abel

/-- Locally trivial crossed homomorphisms, with pointwise addition. -/
def cocycles : AddSubgroup (Cochain E) where
  carrier := {c | (∀ P, IsOpen {σ | c σ = P}) ∧
    (∀ σ τ, c (σ*τ) = c σ + Affine.Point.map (W' := E) σ.toAlgHom (c τ)) ∧
    (∀ v : InfinitePlace K, locallyTrivial E c v.Completion) ∧
    (∀ v : HeightOneSpectrum (𝓞 K), locallyTrivial E c (v.adicCompletion K))}
  zero_mem' := (zeroRepresentative E).property
  add_mem' := by
    rintro f g ⟨fc,fm,fi,ff⟩ ⟨gc,gm,gi,gf⟩
    refine ⟨IsLocallyConstant.iff_isOpen_fiber.mp
      ((IsLocallyConstant.iff_isOpen_fiber.mpr fc).comp₂
        (IsLocallyConstant.iff_isOpen_fiber.mpr gc) (· + ·)), ?_,
      fun v => local_add E _ (fi v) (gi v), fun v => local_add E _ (ff v) (gf v)⟩
    intro σ τ
    simp only [Pi.add_apply, fm, gm, map_add]
    abel
  neg_mem' := by
    rintro f ⟨fc,fm,fi,ff⟩
    refine ⟨IsLocallyConstant.iff_isOpen_fiber.mp
      ((IsLocallyConstant.iff_isOpen_fiber.mpr fc).comp Neg.neg), ?_,
      fun v => local_neg E _ (fi v), fun v => local_neg E _ (ff v)⟩
    intro σ τ
    simp only [Pi.neg_apply, fm, map_neg]
    abel

/-- The subgroup consisting of the global coboundaries in the registered relation. -/
def boundaries : AddSubgroup (cocycles E) where
  carrier := {f | ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ,
    f.val σ = Affine.Point.map (W' := E) σ.toAlgHom P - P}
  zero_mem' := ⟨0, fun σ => by simp⟩
  add_mem' := by
    rintro f g ⟨P,hP⟩ ⟨Q,hQ⟩
    refine ⟨P+Q, fun σ => ?_⟩
    change f.val σ + g.val σ = _
    rw [hP, hQ, map_add]
    abel
  neg_mem' := by
    rintro f ⟨P,hP⟩
    refine ⟨-P, fun σ => ?_⟩
    change -(f.val σ) = _
    rw [hP, map_neg]
    abel

abbrev Model := (cocycles E) ⧸ boundaries E

private abbrev rep (c : locallyTrivialCocycles E) : cocycles E := ⟨c.val, c.property⟩

def toModel : sha E → Model E := Quot.lift (fun c => (QuotientAddGroup.mk (rep E c) : Model E)) (by
  intro c d h
  exact QuotientAddGroup.eq_iff_sub_mem.mpr h)

theorem toModel_injective : Function.Injective (toModel E) := by
  intro x y
  refine Quot.inductionOn x (fun c => ?_)
  refine Quot.inductionOn y (fun d => ?_)
  intro h
  exact Quot.sound (QuotientAddGroup.eq_iff_sub_mem.mp
    (show (QuotientAddGroup.mk (rep E c) : Model E) = QuotientAddGroup.mk (rep E d) from h))

theorem toModel_surjective : Function.Surjective (toModel E) := by
  intro x
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨Quot.mk _ (⟨c.val,c.property⟩ : locallyTrivialCocycles E),rfl⟩

def equiv : sha E ≃ Model E := Equiv.ofBijective _ ⟨toModel_injective E, toModel_surjective E⟩

private theorem toModel_zero : toModel E (zeroClass E) = 0 := rfl

private theorem toModel_scale (n : ℕ) (x : sha E) :
    toModel E (scaleClass E n x) = n • toModel E x := by
  refine Quot.inductionOn x (fun c => ?_)
  exact map_nsmul (QuotientAddGroup.mk' (boundaries E)) (rep E c) n

/-- Transport gives the explicit quotient exactly the addition of cocycle classes. -/
scoped instance group : AddCommGroup (sha E) := (equiv E).addCommGroup

theorem registered_zero : zeroClass E = (0 : sha E) := by
  apply (equiv E).injective
  change toModel E (zeroClass E) = (equiv E) ((equiv E).symm 0)
  rw [Equiv.apply_symm_apply, toModel_zero]

theorem registered_scale (n : ℕ) (x : sha E) : scaleClass E n x = n • x := by
  apply (equiv E).injective
  change toModel E (scaleClass E n x) = (equiv E) ((equiv E).symm (n • toModel E x))
  rw [Equiv.apply_symm_apply, toModel_scale]

end
end BSDResearch.RegisteredShaGroup

#print axioms BSDResearch.RegisteredShaGroup.toModel_injective
#print axioms BSDResearch.RegisteredShaGroup.toModel_surjective
#print axioms BSDResearch.RegisteredShaGroup.registered_zero
#print axioms BSDResearch.RegisteredShaGroup.registered_scale
