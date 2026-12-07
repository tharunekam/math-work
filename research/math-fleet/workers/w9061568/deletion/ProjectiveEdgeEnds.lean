import ProjectiveEuler

namespace OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveEdgeEnds
open OMA.P_Erdos101_erdos_101_R22_H1
open WallCuts ProjectiveVertexFaces ProjectiveSeam ProjectiveLineEdges
noncomputable section
open scoped Classical Finset

private theorem on_closed_interval {A : Finset Line} {l m : Line} (hm : m ∈ A)
    (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) {a t b s : ℝ}
    (hat : a < t) (htb : t < b)
    (outside : ∀ h ∈ A.erase l, interParam l h ≤ a ∨ b ≤ interParam l h)
    (hs : s ∈ Set.Icc a b) : edgePair A m l t ⊆ projectiveAt A m (linePt l s) := by
  rw [projectiveAt_eq_image hm]
  intro F hF
  have both (d : Bool) : selected A m (pattern A l (linePt l t) d) ∈
      (affineAt A (linePt l s)).image (selected A m) := by
    obtain ⟨hc,hclose⟩ := entire_edge_in_closure hl hn ht hat htb outside d
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hc, hclose s hs⟩, rfl⟩
  rcases Finset.mem_insert.mp hF with h | h
  · exact h.symm ▸ both true
  · exact (Finset.mem_singleton.mp h).symm ▸ both false

private theorem cut_agree {A : Finset Line} {l m : Line} (hm : m ∈ A) (hl : l ∈ A)
    (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0) (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0)
    {a b : ℝ} (ha : a ∉ marks A l) (hb : b ∉ marks A l)
    (eq : lowerCut (marks A l) a = lowerCut (marks A l) b) :
    edgePair A m l a = edgePair A m l b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (cut_classification hm hl hn ht h ha hb).mpr (Or.inl eq)
  · rw [h]
  · exact ((cut_classification hm hl hn ht h hb ha).mpr (Or.inl eq.symm)).symm

private theorem min_lt_max {T : Finset ℝ} (hsize : 2 ≤ T.card) (hne : T.Nonempty) :
    T.min' hne < T.max' hne := by
  by_contra H
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  apply ne
  have h1 := Finset.min'_le T a ha
  have h2 := Finset.min'_le T b hb
  have h3 := Finset.le_max' T a ha
  have h4 := Finset.le_max' T b hb
  linarith [le_of_not_gt H]

theorem two_endpoint_parameters {A : Finset Line} {l m : Line} (hm : m ∈ A) (hl : l ∈ A)
    (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0) (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0)
    (hsize : 2 ≤ (marks A l).card) {E : Finset (Finset Line)}
    (hE : E ∈ primitiveEdges A m l) :
    ∃ a ∈ marks A l, ∃ b ∈ marks A l, a < b ∧
      E ⊆ projectiveAt A m (linePt l a) ∧ E ⊆ projectiveAt A m (linePt l b) := by
  let T := marks A l
  have nonempty : T.Nonempty := Finset.card_pos.mp (by change 0 < (marks A l).card; omega)
  obtain ⟨u,hu,rfl⟩ := (mem_primitiveEdges_iff hm hl hn ht nonempty _).mp hE
  let L := T.filter (fun r => r < u)
  let R := T.filter (fun r => u < r)
  have contains (h : Line) (hh : h ∈ A.erase l) : interParam l h ∈ T :=
    Finset.mem_image.mpr ⟨h, hh, rfl⟩
  let p := T.min' nonempty
  let q := T.max' nonempty
  have hp : p ∈ T := Finset.min'_mem T nonempty
  have hq : q ∈ T := Finset.max'_mem T nonempty
  have hpq : p < q := min_lt_max hsize nonempty
  have low (r : ℝ) (hr : r ∈ T) : p ≤ r := Finset.min'_le T r hr
  have high (r : ℝ) (hr : r ∈ T) : r ≤ q := Finset.le_max' T r hr
  have leftReg : p-1 ∉ T := fun h => by linarith [low _ h]
  have rightReg : q+1 ∉ T := fun h => by linarith [high _ h]
  have cross : edgePair A m l (p-1) = edgePair A m l (q+1) := by
    apply (edgePair_eq_iff hm hl hn ht (a:=p-1) (b:=q+1) (by linarith)
      (fun h hh => ⟨fun e => leftReg (Finset.mem_image.mpr ⟨h,hh,e.symm⟩),
        fun e => rightReg (Finset.mem_image.mpr ⟨h,hh,e.symm⟩)⟩)).mpr
    right
    intro h hh
    constructor <;> linarith [low _ (contains h hh), high _ (contains h hh)]
  have outer (houter : edgePair A m l u = edgePair A m l (p-1)) :
      ∃ a ∈ T, ∃ b ∈ T, a < b ∧ edgePair A m l u ⊆ projectiveAt A m (linePt l a) ∧
        edgePair A m l u ⊆ projectiveAt A m (linePt l b) := by
    refine ⟨p, hp, q, hq, hpq, ?_, ?_⟩
    · rw [houter]
      apply on_closed_interval hm hl hn ht (a:=p-2) (b:=p) (by linarith) (by linarith)
        (fun h hh => Or.inr (low _ (contains h hh)))
      exact ⟨by linarith, le_rfl⟩
    · rw [houter, cross]
      apply on_closed_interval hm hl hn ht (a:=q) (b:=q+2) (by linarith) (by linarith)
        (fun h hh => Or.inl (high _ (contains h hh)))
      exact ⟨le_rfl, by linarith⟩
  by_cases le : L.Nonempty
  · by_cases re : R.Nonempty
    · let a := L.max' le
      let b := R.min' re
      have hA := Finset.mem_filter.mp (Finset.max'_mem L le)
      have hB := Finset.mem_filter.mp (Finset.min'_mem R re)
      have hau : a < u := hA.2
      have hub : u < b := hB.2
      have outside (h : Line) (hh : h ∈ A.erase l) :
          interParam l h ≤ a ∨ b ≤ interParam l h := by
        have hv := contains h hh
        have neq : u ≠ interParam l h := fun e => hu (e.symm ▸ hv)
        rcases lt_or_gt_of_ne neq with H | H
        · exact Or.inr (Finset.min'_le R _ (Finset.mem_filter.mpr ⟨hv,H⟩))
        · exact Or.inl (Finset.le_max' L _ (Finset.mem_filter.mpr ⟨hv,H⟩))
      refine ⟨a,hA.1,b,hB.1,hau.trans hub, ?_, ?_⟩
      · exact on_closed_interval hm hl hn ht hau hub outside ⟨le_rfl,(hau.trans hub).le⟩
      · exact on_closed_interval hm hl hn ht hau hub outside ⟨(hau.trans hub).le,le_rfl⟩
    · have every (r : ℝ) (hr : r ∈ T) : r < u := by
        have neq : u ≠ r := fun e => hu (e.symm ▸ hr)
        rcases lt_or_gt_of_ne neq with H | H
        · exact (re ⟨r, Finset.mem_filter.mpr ⟨hr,H⟩⟩).elim
        · exact H
      apply outer
      symm
      apply (edgePair_eq_iff hm hl hn ht (a:=p-1) (b:=u) (by linarith [every p hp])
        (fun h hh => ⟨fun e => leftReg (Finset.mem_image.mpr ⟨h,hh,e.symm⟩),
          fun e => hu (Finset.mem_image.mpr ⟨h,hh,e.symm⟩)⟩)).mpr
      right
      intro h hh
      exact ⟨by linarith [low _ (contains h hh)], every _ (contains h hh)⟩
  · apply outer
    apply cut_agree hm hl hn ht hu leftReg
    ext r
    simp only [lowerCut, Finset.mem_filter]
    constructor
    · rintro ⟨hr,hs⟩
      exact (le ⟨r, Finset.mem_filter.mpr ⟨hr,hs⟩⟩).elim
    · rintro ⟨hr,hs⟩
      exfalso
      linarith [low r hr]

theorem two_distinct_vertex_endpoints {A : Finset Line} {l m : Line} (hm : m ∈ A)
    (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0) (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0)
    (hsize : 2 ≤ (marks A l).card) {E : Finset (Finset Line)}
    (hE : E ∈ primitiveEdges A m l) :
    ∃ v ∈ lineVerts A l, ∃ w ∈ lineVerts A l, v ≠ w ∧ E ⊆ projectiveAt A m v ∧ E ⊆ projectiveAt A m w := by
  obtain ⟨a,ha,b,hb,hab,h1,h2⟩ := two_endpoint_parameters hm hl hn ht hsize hE
  have vertex (u : ℝ) (hu : u ∈ marks A l) : linePt l u ∈ lineVerts A l := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hu
    rw [linePt_interParam hn (ht k hk)]
    exact Finset.mem_image.mpr ⟨k,hk,rfl⟩
  exact ⟨linePt l a, vertex a ha, linePt l b, vertex b hb,
    fun e => hab.ne (linePt_inj hn e), h1, h2⟩

end
end OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveEdgeEnds
