import ThreeUnmatchedAntipodalObservers

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.NearPerfectGeometry
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

theorem matching_spectrum_mono {A B : Finset Plane} (sub : A⊆B) : spectrum A⊆spectrum B := by
  intro c hc
  obtain ⟨⟨x,y⟩,off,e⟩ := mem_image.mp hc
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp off
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,e⟩

variable {S T : Finset Plane} {O : Plane} {D : ℝ} {m : ℕ}

/-- With only one globally uncovered vertex the remaining 2m+2 covered points
are an extremal even convex set. Fishburn places them on the original circle. -/
theorem AntipodalCore.not_one_free (H : AntipodalCore S T O D m) (many : 4≤m)
    (size : S.card=2*m+3) (abundant : ∀c∈(spectrum S).erase D,S.card<pairMultiplicity S c)
    {x : Plane} (xs : x∈S) (xf : ∀z∈S,dist x z≠D)
    (unique : ∀y∈S,(∀z∈S,dist y z≠D) → y=x) : False := by
  classical
  let U := S.erase x
  have us : U⊆S := erase_subset _ _
  have cardU : U.card=2*(m+1) := by rw [card_erase_of_mem xs,size]; omega
  have tu : T⊆U := by
    intro z hz
    refine mem_erase.mpr ⟨?_,H.subset hz⟩
    intro equal
    obtain ⟨q,hq,e⟩ := H.covered z hz
    exact xf q (H.subset hq) (equal ▸ e)
  have cov (z : Plane) (zu : z∈U) : ∃q∈U,dist z q=D := by
    obtain ⟨nz,zs⟩ := mem_erase.mp zu
    have has : ∃q∈S,dist z q=D := by
      by_contra! none
      exact nz (unique z zs none)
    obtain ⟨q,hq,e⟩ := has
    refine ⟨q,mem_erase.mpr ⟨?_,hq⟩,e⟩
    intro equal
    exact xf z zs ((dist_comm x z).trans (equal ▸ e))
  have cap (z : Plane) (hz : z∈U) (q : Plane) (hq : q∈U) : dist z q≤D :=
    H.upper z (us hz) q (us hq)
  obtain ⟨p,pt⟩ := card_pos.mp (by rw [H.cardinality]; omega : 0<T.card)
  obtain ⟨q,qt,pq⟩ := H.covered p pt
  have apart : p≠q := by rintro rfl; rw [dist_self] at pq; linarith [H.positive]
  have dmem : D∈spectrum S := mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨H.subset pt,H.subset qt,apart⟩,pq⟩
  have all : spectrum U=spectrum S := by
    apply Finset.Subset.antisymm (matching_spectrum_mono us)
    rw [←H.same]
    exact matching_spectrum_mono tu
  have cS := card_erase_of_mem dmem
  rw [H.short_count] at cS
  have few : (spectrum U).card=m+1 := by rw [all]; omega
  obtain ⟨P,R,circleU⟩ := extremal_even_circle (m:=m+1) (by omega) U cardU
    (covered_convexIndependent cap cov) few
  have same_center : P=O := by
    by_contra ne
    have bound := circle_palette_capacity T O P (D/2) {R^2} ne H.circle
      (fun z hz=>mem_singleton.mpr (congrArg (fun t : ℝ=>t^2) (circleU z (tu hz))))
    rw [H.cardinality,card_singleton] at bound
    omega
  subst P
  have radius : R=D/2 := (circleU p (tu pt)).symm.trans (H.circle p pt)
  have shell (z : Plane) (hz : z∈U) : dist z O=D/2 := (circleU z hz).trans radius
  have split (z : Plane) (hz : z∈S) : z∈U ∨ z=x := by
    by_cases e : z=x
    · exact Or.inr e
    · exact Or.inl (mem_erase.mpr ⟨e,hz⟩)
  by_cases center : x=O
  · obtain ⟨c,hc,other⟩ : ∃c∈(spectrum S).erase D,c≠D/2 := by
      by_contra! full
      have lim := card_le_card (show (spectrum S).erase D ⊆ {D/2} from
        fun c hc=>mem_singleton.mpr (full c hc))
      rw [H.short_count,card_singleton] at lim
      omega
    have missing (z : Plane) (hz : z∈U) : dist z x≠c := by rw [center,shell z hz]; exact other.symm
    have rare := rare_of_absent_spokes us split missing cov cap (mem_erase.mp hc).2
    exact (not_lt_of_ge (mem_filter.mp rare).2.2) (abundant c hc)
  · have xc := H.free_radius (by omega) xs xf center
    have allcircle (z : Plane) (hz : z∈S) : dist z O=D/2 := by
      rcases split z hz with zu|rfl
      · exact shell z zu
      · exact xc
    have bound := anchored_circle_capacity S O p (D/2) (by linarith [H.positive]) (H.circle p pt)
      allcircle (shortSquares S D) (fun z hz=>H.old_spoke pt hz (allcircle z hz))
    rw [size,H.square_count] at bound
    omega

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.matching_spectrum_mono
#print axioms Erdos132.NearPerfectMatching.AntipodalCore.not_one_free
