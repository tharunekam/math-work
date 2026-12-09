import SkeletonChain.SkeletonRelease
import W57ComponentSweep
import W57TriangleFreeTranslationBarrier

open Set Metric
open scoped Classical

namespace W57.UnitSweepMotion

open E99.Release
open W57.ActiveConnectivity

private theorem covered {ι : Type*} (f : ι → ℂ) :
    ∀ (L : List ι), L.IsChain (fun i j => dist (f i) (f j) ≤ 1) →
      ∀ z ∈ polyline (L.map f), ∃ i ∈ L, ∃ j ∈ L,
        dist (f i) (f j) ≤ 1 ∧ z ∈ segment ℝ (f i) (f j)
  | [], _, z, hz => by simp [polyline] at hz
  | [a], _, z, hz => by
    have he : z = f a := by simpa [polyline] using hz
    subst z
    exact ⟨a,by simp,a,by simp,by simp,left_mem_segment ℝ _ _⟩
  | a::b::L, hc, z, hz => by
    change z ∈ segment ℝ (f a) (f b) ∪ polyline ((b::L).map f) at hz
    rcases List.isChain_cons_cons.mp hc with ⟨hab,ht⟩
    rcases hz with hz | hz
    · exact ⟨a,by simp,b,by simp,hab,hz⟩
    · obtain ⟨i,hi,j,hj,hd,hs⟩ := covered f (b::L) ht z hz
      exact ⟨i,List.mem_cons_of_mem _ hi,j,List.mem_cons_of_mem _ hj,hd,hs⟩

private theorem mem_swept_vertical {p v z : ℂ} {lo hi : ℝ} (hlh : lo ≤ hi)
    (hz : z ∈ segment ℝ (p+hi • v) (p+lo • v)) :
    ∃ t ∈ Icc lo hi, z = p+t • v := by
  obtain ⟨s,⟨hs0,hs1⟩,rfl⟩ := (segment_eq_image_lineMap ℝ (p+hi • v) (p+lo • v) ▸ hz :)
  refine ⟨(1-s)*hi+s*lo,⟨?_,?_⟩,?_⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hlh)]
  · nlinarith only [mul_nonneg hs0 (sub_nonneg.mpr hlh)]
  · simp only [AffineMap.lineMap_apply_module',Complex.real_smul,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    ring

/-- A polygonal path in the stationary sites is disjoint from the swept route of a
moving unit path at every relatively maximal placement. The moving route starts
at b shifted by hi, follows b vertically to lo, then follows the moving path at lo. -/
theorem sweep_disjoint_of_maximal {ι : Type*} [Fintype ι] {P : ι → ℂ} {D : ℝ}
    (hM : TriangleFreeMaximal P D) (S : Finset ι)
    (hcut : ∀ i ∈ S, ∀ j ∉ S, dist (P i) (P j) ≠ 1)
    (v : ℂ) {lo hi : ℝ} (hlh : lo ≤ hi)
    (hfits : ∀ t ∈ Icc lo hi, ∀ i ∈ S, ∀ j ∉ S, dist (P i+t • v) (P j) ≤ D)
    (fixed : List ι) (hout : ∀ i ∈ fixed, i ∉ S)
    (hf : fixed.IsChain (fun i j => dist (P i) (P j) = 1))
    (b : ι) (movingTail : List ι) (hin : ∀ i ∈ b::movingTail, i ∈ S)
    (hm : (b::movingTail).IsChain (fun i j => dist (P i) (P j) = 1)) :
    Disjoint (polyline (fixed.map P))
      (polyline ((P b+hi • v)::((b::movingTail).map (fun i => P i+lo • v)))) := by
  classical
  have cross (t : ℝ) (i j : ι) : dist (t • v) (P j-P i) = dist (P i+t • v) (P j) := by
    rw [dist_eq_norm,dist_eq_norm,show t • v-(P j-P i) = P i+t • v-P j by abel]
  have sep (t : ℝ) (ht : t ∈ Icc lo hi) (i : ι) (hiS : i ∈ S) (j : ι) (hjS : j ∉ S) :
      1 ≤ dist (P i+t • v) (P j) := by
    rw [← cross]
    apply triangleFree_translation_separated hM S hcut (t • v) _
      (P j-P i) (mem_crossCenters.mpr ⟨i,hiS,j,hjS,rfl⟩)
    intro c hc
    obtain ⟨u,hu,w,hw,rfl⟩ := mem_crossCenters.mp hc
    rw [cross]
    exact hfits t ht u hu w hw
  rw [Set.disjoint_left]
  intro z hzf hzm
  obtain ⟨j,hj,k,hk,hjk,hz⟩ := covered P fixed (hf.imp (fun _ _ h => h.le)) z hzf
  have deny (t : ℝ) (ht : t ∈ Icc lo hi) (i u : ι) (hiS : i ∈ S) (huS : u ∈ S)
      (he : dist (P i+t • v) (P u+t • v) ≤ 1)
      (hmz : z ∈ segment ℝ (P i+t • v) (P u+t • v)) : False := by
    have hg := W57.ComponentSweep.separated_segments_gap he hjk hmz hz
      (sep t ht i hiS j (hout _ hj)) (sep t ht i hiS k (hout _ hk))
      (sep t ht u huS j (hout _ hj)) (sep t ht u huS k (hout _ hk))
    norm_num at hg
  change z ∈ segment ℝ (P b+hi • v) (P b+lo • v) ∪
    polyline ((b::movingTail).map (fun i => P i+lo • v)) at hzm
  rcases hzm with hzm | hzm
  · obtain ⟨t,ht,he⟩ := mem_swept_vertical hlh hzm
    apply deny t ht b b (hin _ (by simp)) (hin _ (by simp)) (by simp)
    rw [he]
    exact left_mem_segment ℝ _ _
  · have hc : (b::movingTail).IsChain
        (fun i j => dist (P i+lo • v) (P j+lo • v) ≤ 1) := by
      apply hm.imp
      intro i j h
      simpa only [dist_add_right] using h.le
    obtain ⟨i,hiS,u,huS,he,hs⟩ := covered _ _ hc z hzm
    exact deny lo ⟨le_rfl,hlh⟩ i u (hin _ hiS) (hin _ huS) he hs

#print axioms sweep_disjoint_of_maximal

end W57.UnitSweepMotion
