import W57SweepCrossing
import W57VerticalCut
import W57UnitComponentLists
import W57ComponentSweep

open Set Metric E99.Release
open scoped Classical
namespace W57.InteriorTranslations

private theorem path_covered {ι : Type*} (P : ι → ℂ) :
    ∀ L : List ι, L.IsChain (fun i j => dist (P i) (P j)=1) →
      ∀ z ∈ polyline (L.map P), ∃ i ∈ L, ∃ j ∈ L,
        dist (P i) (P j) ≤ 1 ∧ z ∈ segment ℝ (P i) (P j)
  | [],_,z,h => by simp [polyline] at h
  | [i],_,z,h => by
    have hz : z=P i := by simpa [polyline] using h
    exact ⟨i,by simp,i,by simp,by simp,hz ▸ left_mem_segment ℝ _ _⟩
  | i::j::L,h,z,hz => by
    change z ∈ segment ℝ (P i) (P j) ∪ polyline ((j::L).map P) at hz
    rcases List.isChain_cons_cons.mp h with ⟨hij,hc⟩
    rcases hz with hz|hz
    · exact ⟨i,by simp,j,by simp,hij.le,hz⟩
    · obtain ⟨p,hp,q,hq,he,hz⟩ := path_covered P (j::L) hc z hz
      exact ⟨p,List.mem_cons_of_mem _ hp,q,List.mem_cons_of_mem _ hq,he,hz⟩

private theorem separate_paths {ι : Type*} (P : ι → ℂ) (F M : List ι)
    (hf : F.IsChain (fun i j => dist (P i) (P j)=1))
    (hm : M.IsChain (fun i j => dist (P i) (P j)=1))
    (hs : ∀ i∈F, ∀ j∈M, 1 ≤ dist (P i) (P j)) :
    Disjoint (polyline (F.map P)) (polyline (M.map P)) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨a,ha,b,hb,hab,hz⟩ := path_covered P F hf z hz
  obtain ⟨c,hc,d,hd,hcd,hz'⟩ := path_covered P M hm z hz'
  have gap := W57.ComponentSweep.separated_segments_gap hab hcd hz hz'
    (hs a ha c hc) (hs a ha d hd) (hs b hb c hc) (hs b hb d hd)
  norm_num at gap

/-- A second unit-connected group disjoint from a horizontal diameter unit path admits
a common nonzero vertical translation putting all its sites strictly inside the hull. -/
theorem exists_interior_shift {ι : Type*} {K : Set ℂ} {D : ℝ} (hk : IsCompact K)
    (hs : StrictConvex ℝ K) (hD : 0<D) (h0 : (0:ℂ)∈K) (hd : (D:ℂ)∈K)
    (width : ∀ x∈K, ∀ y∈K, dist x y ≤ D) (P : ι → ℂ) (S : Finset ι) (hne : S.Nonempty)
    (hsite : ∀ i, P i∈K) (neq0 : ∀ i∈S, P i≠0) (neqD : ∀ i∈S, P i≠(D:ℂ))
    {a d : ι} (ha : P a=0) (hpd : P d=(D:ℂ)) (F : List ι)
    (hf : (a::F).IsChain (fun i j => dist (P i) (P j)=1))
    (hfend : (a::F).getLast (by simp)=d)
    (hsep : ∀ i∈a::F, ∀ j∈S, 1 ≤ dist (P i) (P j))
    (hmotion : ∀ b∈S, ∀ e∈S, ∃ M : List ι, (∀ i∈b::M, i∈S) ∧
      (b::M).IsChain (fun i j => dist (P i) (P j)=1) ∧ (b::M).getLast (by simp)=e) :
    ∃ t : ℝ, t≠0 ∧ ∀ i∈S, P i+t • Complex.I ∈ interior K := by
  classical
  obtain ⟨lo,hi,hlo,hhi,fit,⟨b,hb,hbt,hpos⟩,⟨e,he,heb,hneg⟩⟩ :=
    W57.VerticalCut.opposite_contacts hk hs hD h0 hd width P S hne (fun i _ => hsite i) neq0 neqD
  have existsSide : lo≠0 ∨ hi≠0 := by
    by_contra! h
    obtain ⟨rfl,rfl⟩ := h
    simp only [zero_smul,add_zero] at hbt hpos heb hneg
    obtain ⟨M,hM,hm,hmend⟩ := hmotion b hb e he
    obtain ⟨bd0,bdD⟩ := W57.DiameterChart.endpoints_boundary hD h0 hd width
    let o : ℂ := ((D/2:ℝ):ℂ)
    have ho : o ∈ openSegment ℝ (P a) (P d) := by
      rw [ha,hpd]
      refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
      apply Complex.ext <;> simp [o,Complex.real_smul] <;> ring
    have orient (z : ℂ) : ccr (P d-o) (z-o)=D/2*z.im := by
      rw [hpd]
      simp only [ccr,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,
        Complex.sub_im,o,Complex.ofReal_re,Complex.ofReal_im]
      ring
    have inside (i : ι) (L : List ι) : ∀ z∈P i::L.map P, z∈K := by
      intro z hz
      change z ∈ (i::L).map P at hz
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
      exact hsite j
    have hget (i : ι) (L : List ι) :
        (P i::L.map P).getLast (by simp)=P ((i::L).getLast (by simp)) := by
      change ((i::L).map P).getLast _ = _
      rw [List.getLast_map (by simp)]
    obtain ⟨z,hz,hz'⟩ := W57.SweepCrossing.polylines_meet_of_container hs (inside a F)
      ((hget a F).trans (congrArg P hfend)) (inside b M) ((hget b M).trans (congrArg P hmend))
      (by simpa only [ha] using bd0) (by simpa only [hpd] using bdD) hbt heb ho ((orient _).symm ▸ mul_pos (by positivity) hpos)
      ((orient _).symm ▸ mul_neg_of_pos_of_neg (by positivity) hneg)
    exact Set.disjoint_left.mp (separate_paths P _ _ hf hm (fun i hi j hj => hsep i hi j (hM j hj))) hz hz'
  obtain ⟨s,hns,hfit⟩ : ∃ s : ℝ, s≠0 ∧ s∈Icc lo hi := by
    rcases existsSide with h|h
    · exact ⟨lo,h,le_rfl,hlo.trans hhi⟩
    · exact ⟨hi,h,hlo.trans hhi,le_rfl⟩
  refine ⟨s/2,div_ne_zero hns (by norm_num),?_⟩
  intro i hiS
  have hneq : P i≠P i+s • Complex.I := by
    intro heq
    have hh := congrArg Complex.im heq
    rw [W57.DiameterChart.shift] at hh
    change (P i).im=(P i).im+s at hh
    exact hns (by linarith)
  apply hs.openSegment_subset (hsite i) (fit s hfit i hiS) hneq
  refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
  simp only [smul_add,smul_smul]
  module

#print axioms exists_interior_shift

end W57.InteriorTranslations
