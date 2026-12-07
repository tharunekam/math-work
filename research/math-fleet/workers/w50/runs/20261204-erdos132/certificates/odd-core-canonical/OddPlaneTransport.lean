import OddRealRarity
import OddOrbitCapacity

namespace Erdos132.OddPlaneTransport

open OddGridAxis OddGridSpectrum OddSignedOrbit OddOrbitPure OddRealRarity MarkedCoreTransfer
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

noncomputable abbrev e : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr
noncomputable def model (A : Finset ℂ) : Finset Plane := A.image e
noncomputable def complexSites (S : Finset Plane) : Finset ℂ := S.image e.symm
def square (d : ℝ) : ℂ := ((d^2 : ℝ):ℂ)

theorem model_count (A : Finset ℂ) : (model A).card=A.card :=
  Finset.card_image_of_injective _ e.injective

theorem model_inverse (S : Finset Plane) : model (complexSites S)=S := by
  classical
  ext v
  simp [model,complexSites,Finset.image_image,Function.comp_def]

theorem inverse_member {A : Finset ℂ} {v : Plane} (h : v∈model A) : e.symm v∈A := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  simpa using hz

theorem spectrum_image (A : Finset ℂ) : palette A=(spectrum (model A)).image square := by
  classical
  ext d
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,off,eq⟩ := Finset.mem_image.mp h
    obtain ⟨xa,ya,ne⟩ := Finset.mem_offDiag.mp off
    have vx : e x∈model A := Finset.mem_image_of_mem _ xa
    have vy : e y∈model A := Finset.mem_image_of_mem _ ya
    exact Finset.mem_image.mpr ⟨dist x y,Finset.mem_image.mpr ⟨(e x,e y),
      Finset.mem_offDiag.mpr ⟨vx,vy,e.injective.ne ne⟩,e.dist_map x y⟩,eq⟩
  · intro h
    obtain ⟨t,ht,et⟩ := Finset.mem_image.mp h
    obtain ⟨⟨v,w⟩,off,eq⟩ := Finset.mem_image.mp ht
    obtain ⟨va,wa,ne⟩ := Finset.mem_offDiag.mp off
    refine Finset.mem_image.mpr ⟨(e.symm v,e.symm w),Finset.mem_offDiag.mpr
      ⟨inverse_member va,inverse_member wa,e.symm.injective.ne ne⟩,?_⟩
    exact (congrArg square ((e.symm.dist_map v w).trans eq)).trans et

theorem arc_bound (A : Finset ℂ) (d : ℂ) :
    (OddOrbitCapacity.encodedArcs (model A) square d).card≤(arc A d).card := by
  classical
  let S := OddOrbitCapacity.encodedArcs (model A) square d
  let f (p : Plane×Plane) := (e.symm p.1,e.symm p.2)
  have inj : Function.Injective f := by
    intro u v h
    exact Prod.ext (e.symm.injective (congrArg Prod.fst h)) (e.symm.injective (congrArg Prod.snd h))
  have sub : S.image f⊆arc A d := by
    intro a ha
    obtain ⟨⟨v,w⟩,h,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨off,eq⟩ := Finset.mem_filter.mp h
    obtain ⟨va,wa,ne⟩ := Finset.mem_offDiag.mp off
    exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
      ⟨inverse_member va,inverse_member wa,e.symm.injective.ne ne⟩,
      (congrArg square (e.symm.dist_map v w)).trans eq⟩
  have bound := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ inj] at bound

theorem rare_bound (A : Finset ℂ) : (rare A).card≤(rareDistances (model A)).card := by
  apply OddOrbitCapacity.rare_of_reduced_capacities _ square
  · rw [←spectrum_image]
    exact Finset.filter_subset _ _
  · intro t ht
    have good := (Finset.mem_filter.mp ht).2
    have lower := arc_bound A t
    rw [model_count]
    omega

theorem capped {m : ℕ} (large : 8≤m) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1))
    {A : Finset ℂ} (sub : grid (2*m+1)⊆A) (center : (0:ℂ)∈A)
    (cap : (spectrum (model A)).card+6≤3*m) : 2≤(rareDistances (model A)).card := by
  have bounded : (palette A).card≤(spectrum (model A)).card := by
    rw [spectrum_image]
    exact Finset.card_image_le
  exact (OddRealRarity.capped large hz sub center (by omega)).trans (rare_bound A)

#print axioms model_inverse
#print axioms spectrum_image
#print axioms arc_bound
#print axioms rare_bound
#print axioms capped

end Erdos132.OddPlaneTransport
