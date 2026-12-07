import W57VerticalCut
import W57UnitComponentLists
import W57StrictBallHull
import W57SweepIncompatibility

open Set Metric E99.Release
open scoped Classical
namespace W57.ActiveConnectivity

/-- A relatively contact-maximal triangle-free placement whose horizontal diameter
endpoints are joined by a unit path has a connected unit graph. -/
theorem normalized_connected {ι : Type*} [Fintype ι] {P : ι → ℂ} {D : ℝ}
    (hM : TriangleFreeMaximal P D) {a d : ι} (had : UnitReach P a d)
    (ha : P a = 0) (hd : P d = (D:ℂ)) (hD : 0 < D) :
    ∀ i j, UnitReach P i j := by
  classical
  have distinct : P a ≠ P d := by
    rw [ha,hd]
    exact (Complex.ofReal_ne_zero.mpr hD.ne').symm
  have hdist : dist (P a) (P d) = D := by
    rw [ha,hd,dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD]
  have wide : ∀ x ∈ Set.range P, ∀ y ∈ Set.range P, dist x y ≤ D := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    by_cases h : i=j
    · simpa [h] using hD.le
    · exact (hM.1 i j h).2
  obtain ⟨K,hsub,hk,hs,_,_,width⟩ := W57.StrictBallHull.exists_strict_container
    wide (Set.mem_range_self a) (Set.mem_range_self d) distinct hdist
  have site (i : ι) : P i ∈ K := hsub (Set.mem_range_self i)
  have h0 : (0:ℂ) ∈ K := ha ▸ site a
  have hdiam : (D:ℂ) ∈ K := hd ▸ site d
  obtain ⟨bd0,bdD⟩ := W57.DiameterChart.endpoints_boundary hD h0 hdiam width
  have inj : Function.Injective P := by
    intro i j he
    by_contra hn
    have h := (hM.1 i j hn).1
    rw [he,dist_self] at h
    linarith
  have allreach (w : ι) : UnitReach P a w := by
    by_contra hw
    obtain ⟨S,hne,hcut,⟨F,hout,hF,hFl⟩,hpaths⟩ := component_lists_of_unreachable had hw
    have ao : a ∉ S := hout a (by simp)
    have dout : d ∉ S := hout d (hFl ▸ List.getLast_mem (l:=a::F) (by simp))
    have neq0 (i : ι) (hi : i ∈ S) (h : P i = 0) : False := ao (inj (h.trans ha.symm) ▸ hi)
    have neqD (i : ι) (hi : i ∈ S) (h : P i = (D:ℂ)) : False := dout (inj (h.trans hd.symm) ▸ hi)
    obtain ⟨lo,hi,hlo,hhi,fit,⟨b,hb,btop,bpos⟩,⟨e,he,ebot,eneg⟩⟩ :=
      W57.VerticalCut.opposite_contacts hk hs hD h0 hdiam width P S hne
        (fun i _ => site i) neq0 neqD
    obtain ⟨M,hin,hMpath,hMl⟩ := hpaths b hb e he
    let o : ℂ := ((D/2:ℝ):ℂ)
    have ho : o ∈ openSegment ℝ (P a) (P d) := by
      rw [ha,hd]
      refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
      apply Complex.ext <;> simp [o,Complex.real_smul] <;> ring
    have orient (z : ℂ) : ccr (P d-o) (z-o) = D/2*z.im := by
      rw [hd]
      simp only [ccr,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,
        o,Complex.ofReal_re,Complex.ofReal_im]
      ring
    exact W57.UnitSweepMotion.no_crossing_cut hM S hcut hs site width Complex.I
      (hlo.trans hhi) fit F hout hF hFl M hin hMpath hMl (by simpa only [ha] using bd0) (by simpa only [hd] using bdD)
      btop ebot ho ((orient _).symm ▸ mul_pos (by positivity) bpos)
      ((orient _).symm ▸ mul_neg_of_pos_of_neg (by positivity) eneg)
  exact fun i j => (UnitReach.reverse (allreach i)).trans (allreach j)

#print axioms normalized_connected

end W57.ActiveConnectivity
