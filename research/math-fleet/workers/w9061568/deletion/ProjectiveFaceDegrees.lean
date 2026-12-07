import ProjectiveEuler

/-! Double counting the faces along actual projective edges. -/
namespace OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveFaceDegrees
open OMA.P_Erdos101_erdos_101_R22_H1
open WallCuts ProjectiveVertexFaces ProjectiveSeam ProjectiveLineEdges ProjectiveEuler
noncomputable section
open scoped Classical Finset BigOperators

def faceDegree (A : Finset Line) (m : Line) (F : Finset Line) : ℕ :=
  ∑ l ∈ A, ((primitiveEdges A m l).filter (fun E => F ∈ E)).card

theorem sum_face_degrees {A : Finset Line} {m : Line} (hm : m ∈ A)
    (hsize : ∀ l ∈ A, (A.erase l).Nonempty)
    (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0) :
    (∑ F ∈ ProjectiveFaceCount.representatives A m, faceDegree A m F) =
      2 * ∑ v ∈ verts A, mult A v := by
  let R := ProjectiveFaceCount.representatives A m
  have count (l : Line) (hl : l ∈ A) (E : Finset (Finset Line))
      (hE : E ∈ primitiveEdges A m l) :
      (∑ F ∈ R, if F ∈ E then (1 : ℕ) else 0) = 2 := by
    have ht (k : Line) (hk : k ∈ A.erase l) := hnp l hl k
      (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
    obtain ⟨k,hk⟩ := hsize l hl
    have hmarks : (marks A l).Nonempty := ⟨interParam l k, Finset.mem_image.mpr ⟨k,hk,rfl⟩⟩
    obtain ⟨u,hu,eq⟩ := (mem_primitiveEdges_iff hm hl (hnz l hl) ht hmarks _).mp hE
    have sub : E ⊆ R := by
      rw [eq, ← incident_faces_at_regular hm hl (hnz l hl) ht hu]
      exact Finset.filter_subset _ _
    have filt : R.filter (fun F => F ∈ E) = E := by
      ext F
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hf => ⟨sub hf, hf⟩⟩
    rw [← Finset.card_filter, filt]
    exact two_faces_per_primitive_edge hm hl (hnz l hl) ht ⟨k,hk⟩ hE
  calc
    _ = ∑ l ∈ A, ∑ F ∈ R, ∑ E ∈ primitiveEdges A m l, if F ∈ E then (1 : ℕ) else 0 := by
      simp only [faceDegree, Finset.card_filter]
      rw [Finset.sum_comm]
    _ = ∑ l ∈ A, 2 * (primitiveEdges A m l).card := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.sum_comm]
      calc
        _ = ∑ _E ∈ primitiveEdges A m l, (2 : ℕ) := Finset.sum_congr rfl (count l hl)
        _ = 2 * (primitiveEdges A m l).card := by simp [Nat.mul_comm]
    _ = _ := by rw [← Finset.mul_sum, sum_primitive_edges A hm hnz hnp]

private theorem member_side {A : Finset Line} {m l : Line} {u : ℝ} {F : Finset Line}
    (hf : F ∈ edgePair A m l u) :
    ∃ b : Bool, F = selected A m (pattern A l (linePt l u) b) := by
  simp only [edgePair, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with h | h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

private theorem shared_ordered {A : Finset Line} {m l : Line} (hm : m ∈ A)
    (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0) (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0)
    {a b : ℝ} (hab : a < b) (ha : a ∉ marks A l) (hb : b ∉ marks A l)
    {P : Finset Line} (hfa : P ∈ edgePair A m l a) (hfb : P ∈ edgePair A m l b) :
    edgePair A m l a = edgePair A m l b := by
  have regular {u : ℝ} (hu : u ∉ marks A l) (h : Line) (hh : h ∈ A.erase l) : u ≠ interParam l h :=
    fun e => hu (Finset.mem_image.mpr ⟨h,hh,e.symm⟩)
  have real {u : ℝ} (hu : u ∉ marks A l) (s : Bool) :
      pattern A l (linePt l u) s ∈ chambers A := by
    refine realized hl hn _ (evalL_linePt_self hn u) ?_ s
    intro h hh
    rw [evalL_linePt_eq_mul_sub (ht h hh)]
    exact mul_ne_zero (sub_ne_zero.mpr (regular hu h hh)) (ht h hh)
  obtain ⟨s, hs⟩ := member_side hfa
  obtain ⟨t, ht'⟩ := member_side hfb
  apply (edgePair_eq_iff hm hl hn ht hab (fun k hk => ⟨regular ha k hk,regular hb k hk⟩)).mpr
  rcases selected_eq_cases (real ha s) (real hb t) (hs.symm.trans ht') with same | opposite
  · left
    intro k hk inside
    have flip := (crosses_iff hk (ht k hk) hab (regular ha k hk) (regular hb k hk) s).mpr inside
    have he := Finset.ext_iff.mp same k
    simp only [mem_other hk] at flip he
    tauto
  · right
    intro k hk
    apply (crosses_iff hk (ht k hk) hab (regular ha k hk) (regular hb k hk) s).mp
    have he := Finset.ext_iff.mp opposite k
    simpa only [Finset.mem_sdiff, Finset.mem_of_mem_erase hk, true_and, mem_other hk] using he

theorem shared_face_forces_same_edge {A : Finset Line} {m l : Line} (hm : m ∈ A)
    (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0) (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0)
    (hne : (marks A l).Nonempty) {E D : Finset (Finset Line)}
    (hE : E ∈ primitiveEdges A m l) (hD : D ∈ primitiveEdges A m l)
    {F : Finset Line} (hFE : F ∈ E) (hFD : F ∈ D) : E = D := by
  obtain ⟨a,ha,rfl⟩ := (mem_primitiveEdges_iff hm hl hn ht hne _).mp hE
  obtain ⟨b,hb,rfl⟩ := (mem_primitiveEdges_iff hm hl hn ht hne _).mp hD
  rcases lt_trichotomy a b with H | H | H
  · exact shared_ordered hm hl hn ht H ha hb hFE hFD
  · rw [H]
  · exact (shared_ordered hm hl hn ht H hb ha hFD hFE).symm

theorem degree_eq_supporting_lines {A : Finset Line} {m : Line} (hm : m ∈ A)
    (hsize : ∀ l ∈ A, (A.erase l).Nonempty)
    (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0) (F : Finset Line) :
    faceDegree A m F = (A.filter (fun l => ∃ E ∈ primitiveEdges A m l, F ∈ E)).card := by
  rw [faceDegree, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨k,hk⟩ := hsize l hl
  have hmarks : (marks A l).Nonempty := ⟨interParam l k, Finset.mem_image.mpr ⟨k,hk,rfl⟩⟩
  have ht (k : Line) (hk : k ∈ A.erase l) :=
    hnp l hl k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
  by_cases h : ∃ E ∈ primitiveEdges A m l, F ∈ E
  · obtain ⟨E,he,hf⟩ := h
    have eq : ((primitiveEdges A m l).filter (fun D => F ∈ D)) = {E} := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hd,hfd⟩
        exact shared_face_forces_same_edge hm hl (hnz l hl) ht hmarks hd he hfd hf
      · rintro rfl
        exact ⟨he,hf⟩
    have yes : ∃ D ∈ primitiveEdges A m l, F ∈ D := ⟨E,he,hf⟩
    simp [eq,yes]
  · have eq : ((primitiveEdges A m l).filter (fun D => F ∈ D)) = ∅ := by
      ext D
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hD,hF⟩
      exact h ⟨D,hD,hF⟩
    simp [h,eq]

end
end OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveFaceDegrees
