import ThreeSiteNewCircleColour
import ExtraRadiusReflection
import DiameterEndpointThreshold

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.NearPerfectGeometry
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

theorem matching_short_squares_card (S : Finset Plane) (D : ℝ) :
    (shortSquares S D).card=((spectrum S).erase D).card := by
  classical
  apply card_image_of_injOn
  intro x hx y hy eq
  have xp := Erdos132.CollinearRare.realized_pos (mem_erase.mp hx).2
  have yp := Erdos132.CollinearRare.realized_pos (mem_erase.mp hy).2
  simpa only [Real.sqrt_sq xp.le,Real.sqrt_sq yp.le] using congrArg Real.sqrt eq

theorem complementary_internal_chords (T : Finset Plane) (O : Plane) (R : ℝ) (pos : 0<R)
    (circle : ∀z∈T,dist z O=R) (anti : ∀z∈T,O+O-z∈T)
    (upper : ∀p∈T,∀q∈T,dist p q≤2*R) (c : ℝ) (hc : c∈shortSquares T (2*R)) :
    (2*R)^2-c∈shortSquares T (2*R) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
  obtain ⟨notD,old⟩ := mem_erase.mp hv
  obtain ⟨⟨p,q⟩,edge,len⟩ := mem_image.mp old
  obtain ⟨pt,qt,ne⟩ := mem_offDiag.mp edge
  change dist p q=v at len
  have vp : 0<v := len ▸ dist_pos.mpr ne
  have small : v<2*R := lt_of_le_of_ne (len ▸ upper p pt q qt) notD
  have eq := opposite_distance_sum p q O
  rw [len,circle p pt,circle q qt] at eq
  have other : (2*R)^2-v^2=dist p (O+O-q)^2 := by nlinarith only [eq]
  rw [other]
  apply short_square_edge pt (anti q qt)
  · intro e
    rw [e,dist_self] at other
    nlinarith only [other,(sq_lt_sq₀ vp.le (by positivity : 0≤2*R)).mpr small]
  · intro e
    rw [e] at other
    nlinarith only [other,sq_pos_of_pos vp]

/-- If a concyclic matching core misses any global length, all its omitted
short colors reduce to exactly one physical squared radius. -/
theorem missing_circle_short_palette {S T : Finset Plane} (sub : T⊆S) (three : (S\T).card=3)
    (O : Plane) (R D : ℝ) (pos : 0<R) (circle : ∀z∈T,dist z O=R) (Dmem : D∈spectrum T)
    (high : ∀d∈(spectrum S).erase D,9<pairMultiplicity S d) (missing : spectrum T≠spectrum S) :
    R^2∉shortSquares T D ∧ shortSquares S D=insert (R^2) (shortSquares T D) := by
  classical
  have newRadius (d : ℝ) (ds : d∈spectrum S) (dt : d∉spectrum T) : d=R := by
    have dd : d≠D := fun e=>dt (e.symm ▸ Dmem)
    exact (circle_new_colour_center sub three O R (fun z hz=>(dist_comm O z).trans (circle z hz))
      (Erdos132.CollinearRare.realized_pos ds) dt (high d (mem_erase.mpr ⟨dd,ds⟩))).2
  obtain ⟨d,ds,dt⟩ : ∃d∈spectrum S,d∉spectrum T := by
    by_contra! all
    exact missing (Subset.antisymm (matching_spectrum_mono sub) (fun z hz=>all z hz))
  have eq := newRadius d ds dt
  subst d
  have no : R^2∉shortSquares T D := by
    intro h
    obtain ⟨v,hv,same⟩ := mem_image.mp h
    have vp := Erdos132.CollinearRare.realized_pos (mem_erase.mp hv).2
    have vR : v=R := by simpa only [Real.sqrt_sq vp.le,Real.sqrt_sq pos.le] using congrArg Real.sqrt same
    exact dt (vR ▸ (mem_erase.mp hv).2)
  refine ⟨no,?_⟩
  ext s
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨vd,vs⟩ := mem_erase.mp hv
    by_cases old : v∈spectrum T
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨vd,old⟩))
    · exact mem_insert.mpr (Or.inl (congrArg (fun t : ℝ=>t^2) (newRadius v vs old)))
  · intro h
    rcases mem_insert.mp h with eq|old
    · rw [eq]
      exact mem_image_of_mem _ (mem_erase.mpr ⟨fun e=>dt (e.symm ▸ Dmem),ds⟩)
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp old
      obtain ⟨vd,vt⟩ := mem_erase.mp hv
      exact mem_image_of_mem _ (mem_erase.mpr ⟨vd,matching_spectrum_mono sub vt⟩)

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.complementary_internal_chords
#print axioms Erdos132.NearPerfectMatching.missing_circle_short_palette
