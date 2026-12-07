import BinaryValuationLevels
import Mathlib.RingTheory.DiscreteValuationRing.Basic

namespace Erdos132.StableDVRDiameter
open Finset Erdos132.PlanarGram RamifiedLeadingNorm RamifiedGradeBlocks BinaryValuationLevels
open OMA.S_erdos_132 (rareDistances)

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- An actual DVR provides the abstract leading-completeness hypothesis. -/
theorem complete (pi : R) (hp : Irreducible pi) :
    LeadingComplete (IsLocalRing.residue R) pi := by
  intro x nx
  obtain ⟨k,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible nx hp
  refine ⟨k,IsLocalRing.residue R (u:R),
    (IsLocalRing.residue_ne_zero_iff_isUnit (u:R)).mpr u.isUnit,
    (u:R), ?_,rfl⟩
  simpa only [mul_comm] using hu

theorem uniformizer_residue (pi : R) (hp : Irreducible pi) :
    IsLocalRing.residue R pi=0 := by
  by_contra hn
  exact hp.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit pi).mp hn)

/-- Any ring automorphism of a DVR preserves nonzero residue, even if
its induced action on the residue field is nontrivial. -/
theorem residue_preserved (sigma : R ≃+* R) (a : R)
    (ha : IsLocalRing.residue R a≠0) :
    IsLocalRing.residue R (sigma a)≠0 :=
  (IsLocalRing.residue_ne_zero_iff_isUnit (sigma a)).mpr
    (((IsLocalRing.residue_ne_zero_iff_isUnit a).mp ha).map sigma.toRingHom)

theorem associated_uniformizer (sigma : R ≃+* R) (pi : R) (hp : Irreducible pi) :
    ∃ u : Rˣ, sigma pi=pi*(u:R) := by
  have h : Irreducible (sigma pi) := by
    constructor
    · intro hu
      apply hp.not_isUnit
      simpa using hu.map sigma.symm.toRingHom
    · intro a b eq
      have e : pi=sigma.symm a*sigma.symm b := by
        simpa using congrArg sigma.symm eq
      rcases hp.isUnit_or_isUnit e with ha|hb
      · left
        simpa using ha.map sigma.toRingHom
      · right
        simpa using hb.map sigma.toRingHom
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.associated_of_irreducible hp h
  exact ⟨u,hu.symm⟩

/-- A realized geometric diameter is rare. -/
theorem diameter_rare (A : Finset Plane) (D : ℝ)
    (hd : D ∈ A.offDiag.image (fun p => dist p.1 p.2))
    (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y≤D) : D∈rareDistances A := by
  classical
  have pos : 0<D := by
    obtain ⟨⟨x,y⟩,hxy,heq⟩ := mem_image.mp hd
    change dist x y=D at heq
    rw [←heq]
    exact dist_pos.mpr (mem_offDiag.mp hxy).2.2
  exact mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,
    Erdos132.CongruenceDiameter.class_diameter_bound A (fun _ => ()) D pos
      (fun x hx y hy _ => upper x hx y hy) (fun _ _ _ _ _ => rfl)⟩

/-- If any congruence collision is possible but no diameter edge has
that property, the maximal length internal to the congruence classes
is a second rare distance. -/
theorem collision_excludes_unique_diameter {T : Type*} (A : Finset Plane)
    (tag : Plane → T) (good : ℝ → Prop) (D : ℝ)
    (hd : D ∈ A.offDiag.image (fun p => dist p.1 p.2))
    (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y≤D)
    (detect : ∀ x ∈ A, ∀ y ∈ A, x≠y → (good (dist x y) ↔ tag x=tag y))
    (collision : ∃ x ∈ A, ∃ y ∈ A, x≠y ∧ tag x=tag y)
    (outside : ¬good D) : 2≤(rareDistances A).card := by
  classical
  obtain ⟨d,hr,hgood⟩ := Erdos132.CongruenceDiameter.exists_rare_of_collision A tag good detect collision
  have different : d≠D := fun e => outside (e ▸ hgood)
  have two : 1<(rareDistances A).card := Finset.one_lt_card.mpr
    ⟨d,hr,D,diameter_rare A D hd upper,different⟩
  omega

/-- Pigeonhole form: the congruence classes may be counted independently. -/
theorem collision_of_image_lt {T : Type*} [DecidableEq T] (A : Finset Plane)
    (tag : Plane → T) (small : (A.image tag).card<A.card) :
    ∃ x ∈ A, ∃ y ∈ A, x≠y ∧ tag x=tag y := by
  classical
  by_contra h
  have inj : Set.InjOn tag (A:Set Plane) := by
    intro x hx y hy eq
    by_contra ne
    exact h ⟨x,hx,y,hy,ne,eq⟩
  have le : A.card≤(A.image tag).card :=
    Finset.card_le_card_of_injOn tag (fun x hx => mem_image.mpr ⟨x,hx,rfl⟩) inj
  omega

/-- For an actual stable DVR with arbitrary residue action, a unique
rare diameter must be at least as deep as every realized collision.
No odd-degree, odd ramification or dyadic residue hypothesis is needed. -/
theorem stable_dvr_two_rare (A : Finset Plane) (pi : R) (hp : Irreducible pi)
    (sigma : R ≃+* R) (z : Plane → R) (inj : Set.InjOn z (A:Set Plane))
    (score : ℝ → R)
    (scores : ∀ x ∈ A, ∀ y ∈ A, score (dist x y)=(z x-z y)*sigma (z x-z y))
    (D : ℝ) (hd : D ∈ A.offDiag.image (fun p => dist p.1 p.2))
    (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y≤D)
    (k : ℕ)
    (collision : ∃ x ∈ A, ∃ y ∈ A, x≠y ∧ Prefix pi k (z x)=Prefix pi k (z y))
    (outside : normLevel (IsLocalRing.residue R) pi (score D)<k) :
    2≤(rareDistances A).card := by
  obtain ⟨u,hu⟩ := associated_uniformizer sigma pi hp
  apply collision_excludes_unique_diameter A (fun x => Prefix pi k (z x))
    (fun d => k≤normLevel (IsLocalRing.residue R) pi (score d)) D hd upper
    _ collision (by omega)
  intro x hx y hy ne
  have sep : z x≠z y := fun e => ne (inj hx hy e)
  rw [scores x hx y hy]
  exact level_ge_iff (IsLocalRing.residue R) pi (u:R) sigma.toRingHom hu
    hp.ne_zero (uniformizer_residue pi hp)
    ((IsLocalRing.residue_ne_zero_iff_isUnit (u:R)).mpr u.isUnit)
    (residue_preserved sigma) (complete pi hp) (z x) (z y) sep k

end Erdos132.StableDVRDiameter
#print axioms Erdos132.StableDVRDiameter.complete
#print axioms Erdos132.StableDVRDiameter.uniformizer_residue
#print axioms Erdos132.StableDVRDiameter.residue_preserved
#print axioms Erdos132.StableDVRDiameter.associated_uniformizer
#print axioms Erdos132.StableDVRDiameter.diameter_rare
#print axioms Erdos132.StableDVRDiameter.collision_excludes_unique_diameter
#print axioms Erdos132.StableDVRDiameter.collision_of_image_lt
#print axioms Erdos132.StableDVRDiameter.stable_dvr_two_rare
