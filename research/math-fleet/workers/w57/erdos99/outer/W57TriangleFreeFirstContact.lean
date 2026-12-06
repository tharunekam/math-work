import W57RelativeMaximal

/-! First contact along a translation of a union of unit components in the plane. -/

open Set Metric
open scoped Classical

namespace W57.ActiveConnectivity

variable {ι : Type*} [Fintype ι]

noncomputable def crossCenters (P : ι → ℂ) (S : Finset ι) : Finset ℂ :=
  (S ×ˢ Sᶜ).image (fun e : ι × ι => P e.2-P e.1)

theorem mem_crossCenters {P : ι → ℂ} {S : Finset ι} {c : ℂ} :
    c ∈ crossCenters P S ↔ ∃ i ∈ S, ∃ j ∉ S, P j-P i = c := by
  classical
  constructor
  · intro hc
    obtain ⟨⟨i,j⟩,he,heq⟩ := Finset.mem_image.mp hc
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp he
    exact ⟨i,hi,j,Finset.mem_compl.mp hj,heq⟩
  · rintro ⟨i,hi,j,hj,rfl⟩
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,Finset.mem_compl.mpr hj⟩,rfl⟩

noncomputable def cutTranslate (P : ι → ℂ) (S : Finset ι) (v : ℂ) (i : ι) : ℂ :=
  if i ∈ S then P i+v else P i

/-- Among edges across this cut, every label has at most one neighbor. -/
def CrossMatching (P : ι → ℂ) (S : Finset ι) : Prop :=
  ∀ i j k, (i ∈ S ↔ j ∉ S) → (i ∈ S ↔ k ∉ S) →
    dist (P i) (P j) = 1 → dist (P i) (P k) = 1 → j = k

theorem dist_cutTranslate_cross {P : ι → ℂ} {S : Finset ι} {i j : ι}
    (hi : i ∈ S) (hj : j ∉ S) (v : ℂ) :
    dist (cutTranslate P S v i) (cutTranslate P S v j) = dist v (P j-P i) := by
  simp only [cutTranslate,if_pos hi,if_neg hj,dist_eq_norm]
  rw [show P i+v-P j = v-(P j-P i) by abel]

/-- The true first crossing time, including strict separation at every earlier time. -/
theorem exists_first_unit_center (C : Finset ℂ) (t : ℂ)
    (hstart : ∀ c ∈ C, 1 < dist 0 c)
    (hhit : ∃ c ∈ C, dist t c < 1) :
    ∃ s ∈ Ioc (0:ℝ) 1, (∃ c ∈ C, dist (s • t) c = 1) ∧
      (∀ c ∈ C, 1 ≤ dist (s • t) c) ∧
      ∀ r ∈ Ico (0:ℝ) s, ∀ c ∈ C, 1 < dist (r • t) c := by
  classical
  let d (c : ℂ) (r : ℝ) := dist (r • t) c
  have hcont (c : ℂ) : Continuous (d c) := by dsimp [d]; fun_prop
  let E : Set ℝ := ⋃ c : C, {r | d c r = 1}
  have hE : IsClosed E :=
    isClosed_iUnion_of_finite fun c => isClosed_eq (hcont c) continuous_const
  have memE (r : ℝ) : r ∈ E ↔ ∃ c ∈ C, d c r = 1 := by
    simp [E]
  have reach (c : ℂ) (hc : c ∈ C) {r : ℝ} (hr : 0 ≤ r) (hcr : d c r ≤ 1) :
      ∃ y ∈ Icc (0:ℝ) r, d c y = 1 := by
    have hc0 : 1 ≤ d c 0 := by simpa [d] using (hstart c hc).le
    exact intermediate_value_Icc' hr (hcont c).continuousOn ⟨hcr,hc0⟩
  obtain ⟨c,hc,ht⟩ := hhit
  obtain ⟨r,hr,he⟩ := reach c hc zero_le_one (by simpa [d] using ht.le)
  have hK : IsCompact (Icc (0:ℝ) 1 ∩ E) := isCompact_Icc.inter_right hE
  obtain ⟨s,hs,hmin⟩ := hK.exists_isMinOn
    (show (Icc (0:ℝ) 1 ∩ E).Nonempty from ⟨r,hr,(memE r).mpr ⟨c,hc,he⟩⟩)
    (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  have hpos : 0 < s := by
    by_contra! hn
    have hs0 : s = 0 := le_antisymm hn hs.1.1
    obtain ⟨z,hz,hd⟩ := (memE s).mp hs.2
    have hd0 : dist 0 z = 1 := by simpa [d,hs0] using hd
    exact (hstart z hz).ne' hd0
  have hearly (r : ℝ) (hr : r ∈ Ico (0:ℝ) s) (z : ℂ) (hz : z ∈ C) : 1 < d z r := by
    by_contra! hbad
    obtain ⟨y,hy,hey⟩ := reach z hz hr.1 hbad
    have hyK : y ∈ Icc (0:ℝ) 1 ∩ E :=
      ⟨⟨hy.1,hy.2.trans (hr.2.le.trans hs.1.2)⟩,(memE y).mpr ⟨z,hz,hey⟩⟩
    have hmy : s ≤ y := hmin hyK
    linarith only [hmy,hy.2,hr.2]
  refine ⟨s,⟨hpos,hs.1.2⟩,(memE s).mp hs.2,?_,hearly⟩
  intro z hz
  change 1 ≤ d z s
  by_contra! hbad
  obtain ⟨y,hy,hey⟩ := reach z hz hpos.le hbad.le
  have hys : y < s := lt_of_le_of_ne hy.2 (fun he => hbad.ne (he ▸ hey))
  exact (hearly y ⟨hy.1,hys⟩ z hz).ne' hey

private theorem matching_preserves_triangle_free {P Q : ι → ℂ} (S : Finset ι)
    (h : NoUnitTriangle P)
    (hkeep : ∀ i j, (i ∈ S ↔ j ∈ S) → dist (Q i) (Q j) = dist (P i) (P j))
    (hm : CrossMatching Q S) : NoUnitTriangle Q := by
  classical
  intro i j k hij hjk hik
  have cross (a b c : ι) (hb : a ∈ S ↔ b ∉ S) (hc : a ∈ S ↔ c ∉ S)
      (hab : dist (Q a) (Q b) = 1) (hac : dist (Q a) (Q c) = 1)
      (hbc : dist (Q b) (Q c) = 1) : False := by
    obtain rfl := hm a b c hb hc hab hac
    norm_num at hbc
  by_cases h₁ : i ∈ S ↔ j ∈ S
  · by_cases h₂ : i ∈ S ↔ k ∈ S
    · exact h i j k ((hkeep i j h₁).symm.trans hij)
        ((hkeep j k (h₁.symm.trans h₂)).symm.trans hjk) ((hkeep i k h₂).symm.trans hik)
    · exact cross k i j (by tauto) (by tauto) ((dist_comm _ _).trans hik)
        ((dist_comm _ _).trans hjk) hij
  · by_cases h₂ : i ∈ S ↔ k ∈ S
    · exact cross j i k (by tauto) (by tauto) ((dist_comm _ _).trans hij) hjk hik
    · exact cross i j k (by tauto) (by tauto) hij hik hjk

structure FirstMatchingTranslate (P : ι → ℂ) (S : Finset ι) (t : ℂ) (D s : ℝ) : Prop where
  time : s ∈ Ioc (0:ℝ) 1
  before : ∀ r ∈ Ico (0:ℝ) s, ∀ c ∈ crossCenters P S, 1 < dist (r • t) c
  feasible : Feasible (cutTranslate P S (s • t)) D
  contact : ∃ i ∈ S, ∃ j ∉ S, dist (cutTranslate P S (s • t) i) (cutTranslate P S (s • t) j) = 1
  single_center : ∃ c ∈ crossCenters P S, ∀ i ∈ S, ∀ j ∉ S,
    dist (cutTranslate P S (s • t) i) (cutTranslate P S (s • t) j) = 1 → P j-P i = c
  matching : CrossMatching (cutTranslate P S (s • t)) S
  fixed_vectors : KeepsUnitVectors P (cutTranslate P S (s • t))
  increases : (pairsAt P 1).card < (pairsAt (cutTranslate P S (s • t)) 1).card
  triangle_free : NoUnitTriangle P → NoUnitTriangle (cutTranslate P S (s • t))

/-- A generic endpoint translation that enters a crossing unit disk produces a
first feasible contact graph with a matching of new edges and every old unit vector. -/
theorem exists_first_matching_translate {P : ι → ℂ} {D : ℝ} (hF : Feasible P D)
    (S : Finset ι) (hcut : ∀ i ∈ S, ∀ j ∉ S, dist (P i) (P j) ≠ 1)
    (t : ℂ) (hupper : ∀ c ∈ crossCenters P S, dist t c ≤ D)
    (hhit : ∃ c ∈ crossCenters P S, dist t c < 1)
    (hgeneric : ∀ s ∈ Icc (0:ℝ) 1, ∀ c ∈ crossCenters P S, ∀ d ∈ crossCenters P S,
      dist (s • t) c = 1 → dist (s • t) d = 1 → c = d) :
    ∃ s, FirstMatchingTranslate P S t D s := by
  classical
  have hstart (c : ℂ) (hc : c ∈ crossCenters P S) :
      1 < dist 0 c ∧ dist 0 c ≤ D := by
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_crossCenters.mp hc
    have he : dist (0:ℂ) (P j-P i) = dist (P i) (P j) := by
      rw [dist_eq_norm,dist_eq_norm,show (0:ℂ)-(P j-P i) = P i-P j by abel]
    rw [he]
    have hf := hF i j (fun he => hj (he ▸ hi))
    exact ⟨lt_of_le_of_ne hf.1 (Ne.symm (hcut i hi j hj)),hf.2⟩
  obtain ⟨s,hs,⟨c,hc,hcunit⟩,hsep,hearly⟩ :=
    exists_first_unit_center _ t (fun z hz => (hstart z hz).1) hhit
  let Q := cutTranslate P S (s • t)
  have hsame (i j : ι) (hij : i ∈ S ↔ j ∈ S) : Q j-Q i = P j-P i := by
    by_cases hi : i ∈ S
    · simp only [Q,cutTranslate,if_pos hi,if_pos (hij.mp hi)]; abel
    · simp [Q,cutTranslate,hi,show j ∉ S from fun hj => hi (hij.mpr hj)]
  have hkeep (i j : ι) (hij : i ∈ S ↔ j ∈ S) : dist (Q i) (Q j) = dist (P i) (P j) := by
    simp only [dist_eq_norm,hsame j i hij.symm]
  have hC (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∉ S) : P j-P i ∈ crossCenters P S :=
    mem_crossCenters.mpr ⟨i,hi,j,hj,rfl⟩
  have hseg : s • t ∈ segment ℝ (0:ℂ) t :=
    ⟨1-s,s,sub_nonneg.mpr hs.2,hs.1.le,by ring,by simp⟩
  have hcross (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∉ S) :
      1 ≤ dist (Q i) (Q j) ∧ dist (Q i) (Q j) ≤ D := by
    rw [show dist (Q i) (Q j) = _ from dist_cutTranslate_cross hi hj _]
    refine ⟨hsep _ (hC i hi j hj),?_⟩
    exact (convex_closedBall (P j-P i) D).segment_subset
      (Metric.mem_closedBall.mpr (hstart _ (hC i hi j hj)).2)
      (Metric.mem_closedBall.mpr (hupper _ (hC i hi j hj))) hseg
  have hQ : Feasible Q D := by
    intro i j hij
    by_cases h : i ∈ S ↔ j ∈ S
    · rw [hkeep i j h]; exact hF i j hij
    · by_cases hi : i ∈ S
      · exact hcross i hi j (by tauto)
      · rw [dist_comm]; exact hcross j (by tauto) i hi
  obtain ⟨u,hu,w,hw,he⟩ := mem_crossCenters.mp hc
  have huw : dist (Q u) (Q w) = 1 := (dist_cutTranslate_cross hu hw _).trans (by simpa only [he] using hcunit)
  have hcenter (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∉ S) (hij : dist (Q i) (Q j) = 1) :
      P j-P i = c := by
    apply hgeneric s ⟨hs.1.le,hs.2⟩ _ (hC i hi j hj) _ hc _ hcunit
    exact (dist_cutTranslate_cross hi hj _).symm.trans hij
  have hinj : Function.Injective P := by
    intro i j heq
    by_contra hne
    have h := (hF i j hne).1
    rw [heq,dist_self] at h
    linarith
  have hm : CrossMatching Q S := by
    intro i j k hj hk hij hik
    apply hinj
    by_cases hi : i ∈ S
    · have h := (hcenter i hi j (hj.mp hi) hij).trans (hcenter i hi k (hk.mp hi) hik).symm
      linear_combination h
    · have hjin : j ∈ S := by tauto
      have hkin : k ∈ S := by tauto
      have h := (hcenter j hjin i hi ((dist_comm _ _).trans hij)).trans
        (hcenter k hkin i hi ((dist_comm _ _).trans hik)).symm
      linear_combination -h
  have same_old (i j : ι) (he : dist (P i) (P j) = 1) : i ∈ S ↔ j ∈ S := by
    constructor
    · intro hi; by_contra hj; exact hcut i hi j hj he
    · intro hj; by_contra hi; exact hcut j hj i hi ((dist_comm _ _).trans he)
  have hmem (F : ι → ℂ) (e : ι × ι) : e ∈ pairsAt F 1 ↔
      e.1 ≠ e.2 ∧ dist (F e.1) (F e.2) = 1 := by simp [pairsAt]
  have hsub : pairsAt P 1 ⊆ pairsAt Q 1 := by
    intro e he
    obtain ⟨hne,h⟩ := (hmem P e).mp he
    exact (hmem Q e).mpr ⟨hne,(hkeep _ _ (same_old _ _ h)).trans h⟩
  have hgain : (pairsAt P 1).card < (pairsAt Q 1).card := by
    by_contra! hn
    have heq := Finset.eq_of_subset_of_card_le hsub hn
    have hne : u ≠ w := fun he => hw (he ▸ hu)
    have hin : (u,w) ∈ pairsAt Q 1 := (hmem Q _).mpr ⟨hne,huw⟩
    exact hcut u hu w hw ((hmem P _).mp (heq.symm ▸ hin)).2
  exact ⟨s,hs,hearly,hQ,⟨u,hu,w,hw,huw⟩,⟨c,hc,hcenter⟩,hm,
    fun i j hij => hsame i j (same_old i j hij),hgain,
    fun h => matching_preserves_triangle_free S h hkeep hm⟩

#print axioms exists_first_unit_center
#print axioms exists_first_matching_translate

end W57.ActiveConnectivity
