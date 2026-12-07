import CharacterImage

namespace Erdos132.CharacterField

open Finset DiameterArc OddPlaneTransport RotationDivisibility BisectorRarity
open OMA.S_erdos_132 (rareDistances)

/-- Coalescing old length labels in an injective realization cannot increase
the number of rare labels, for any cardinality or multiplicity pattern. -/
theorem image_rare_le {A : Finset Plane} (f : Plane → Plane) (inj : Set.InjOn f A)
    (copies : ∀ x ∈ A, ∀ y ∈ A, ∀ a ∈ A, ∀ b ∈ A, dist x y = dist a b →
      dist (f x) (f y) = dist (f a) (f b)) :
    (rareDistances (A.image f)).card ≤ (rareDistances A).card := by
  classical
  have pick (d : ℝ) (hd : d ∈ rareDistances (A.image f)) :
      ∃ x ∈ A, ∃ y ∈ A, dist (f x) (f y) = d ∧ dist x y ∈ rareDistances A := by
    obtain ⟨⟨u,v⟩,off,eq⟩ := mem_image.mp (mem_filter.mp hd).1
    obtain ⟨hu,hv,ne⟩ := mem_offDiag.mp off
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact ⟨x,hx,y,hy,eq,CoarsenLengths.pull f inj copies hx hy
      (fun e => ne (congrArg f e)) (eq.symm ▸ hd)⟩
  let D := rareDistances (A.image f)
  have edge (d : D) := pick d.val d.property
  choose x hx y hy de rare using edge
  have unique : Function.Injective (fun d : D => dist (x d) (y d)) := by
    intro i j eq
    apply Subtype.ext
    exact (de i).symm.trans ((copies _ (hx i) _ (hy i) _ (hx j) _ (hy j) eq).trans (de j))
  let g (d : D) : {v // v ∈ rareDistances A} := ⟨dist (x d) (y d),rare d⟩
  have gi : Function.Injective g := fun _ _ eq => unique (congrArg Subtype.val eq)
  simpa [D] using Fintype.card_le_of_injective g gi

theorem model_rare_le {A : Finset ℂ} {R : Subring ℂ} {h : R →+* ℂ}
    (M : CharacterImage.Realization A R h) :
    (rareDistances (model (A.image M.site))).card ≤ (rareDistances (model A)).card := by
  classical
  let g (p : Plane) := e (M.site (e.symm p))
  have target : (model A).image g = model (A.image M.site) := by
    ext v
    simp [model,g,Finset.image_image,Function.comp_def]
  have gi : Set.InjOn g (model A) := by
    intro x hx y hy eq
    exact e.symm.injective (M.injectiveOn (inverse_member hx) (inverse_member hy) (e.injective eq))
  have gc (x : Plane) (hx : x ∈ model A) (y : Plane) (hy : y ∈ model A)
      (a : Plane) (ha : a ∈ model A) (b : Plane) (hb : b ∈ model A)
      (eq : dist x y = dist a b) : dist (g x) (g y) = dist (g a) (g b) := by
    simp only [g,e.dist_map]
    apply M.copies _ (inverse_member hx) _ (inverse_member hy) _ (inverse_member ha) _ (inverse_member hb)
    simpa only [e.symm.dist_map] using eq
  rw [←target]
  exact image_rare_le g gi gc

theorem sites_in_subfield {A : Finset ℂ} {R : Subring ℂ} {h : R →+* ℂ}
    (M : CharacterImage.Realization A R h) (K : Subfield ℂ)
    (rangeK : ∀ v : R, h v ∈ K) (zero : (0:ℂ) ∈ A)
    (recip : ∀ x ∈ A, x⁻¹ ∈ R) : ∀ z ∈ A.image M.site, z ∈ K := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  let r : R := ⟨x⁻¹,recip x hx⟩
  have eq := M.reciprocal x hx 0 zero r (by change x⁻¹=(x-0)⁻¹; rw [sub_zero])
  rw [M.atZero,sub_zero] at eq
  rw [eq]
  exact K.inv_mem (rangeK r)

/-- A field-valued endpoint for which the planar theorem is known rules out
the original one-rare configuration even if several lengths coalesce. -/
theorem connected_two {X : Type*} [TopologicalSpace X]
    (S : Set X) (pre : IsPreconnected S)
    (A : Finset ℂ) (R : Subring ℂ) (rot : containsRotations A R)
    (zero : (0:ℂ) ∈ A) (one : (1:ℂ) ∈ A)
    (cap : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1) (five : 5 ≤ A.card)
    (H : X → R →+* ℂ) (cont : ∀ v : R, ContinuousOn (fun t => H t v) S)
    (unit : ∀ t ∈ S, UnitaryCharacterGap.unitary A R rot (H t))
    {start finish : X} (hs : start ∈ S) (hf : finish ∈ S)
    (base : ∀ v : R, H start v = (v:ℂ)) (K : Subfield ℂ)
    (rangeK : ∀ v : R, H finish v ∈ K)
    (field_two : ∀ B : Finset ℂ, (∀ z ∈ B, z ∈ K) → 5 ≤ B.card →
      2 ≤ (rareDistances (model B)).card) :
    2 ≤ (rareDistances (model A)).card := by
  classical
  by_contra! small
  have few : (rareDistances (model A)).card ≤ 1 := by omega
  obtain ⟨M⟩ := CharacterImage.connected_realization S pre A R rot zero one cap few H cont unit hs hf base
  have reci (x : ℂ) (hx : x ∈ A) : x⁻¹ ∈ R := by
    simpa only [sub_zero] using UnitaryCharacterGap.inverse_mem A R rot zero one cap few hx zero
  have n : 5 ≤ (A.image M.site).card := by rwa [card_image_of_injOn M.injectiveOn]
  have high := field_two _ (sites_in_subfield M K rangeK zero reci) n
  have leq := model_rare_le M
  omega

#print axioms image_rare_le
#print axioms model_rare_le
#print axioms sites_in_subfield
#print axioms connected_two

end Erdos132.CharacterField
