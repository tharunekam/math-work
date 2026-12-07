import ProjectiveCornerCounts
import ProjectiveCornerFlags
import ProjectiveEdgeEnds

/-! The number of actual chamber vertices equals the number of primitive
sides, via the incidence flags between side supports and corner points. -/
namespace OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveCornerDegree
open OMA.P_Erdos101_erdos_101_R22_H1
open WallCuts ProjectiveVertexFaces ProjectiveSeam ProjectiveLineEdges ProjectiveEuler
open ProjectiveFaceDegrees ProjectiveFaceLowerBound ProjectiveFaceDeficit ProjectiveCornerCounts
open ProjectiveEdgeEnds ProjectiveCornerFlags
noncomputable section
open scoped Classical Finset BigOperators

/-- Supporting lines of a primitive face edge for which the point lies on
the support and both neighboring projective face closures contain the point. -/
def localSupports (A : Finset Line) (m : Line) (F : Finset Line) (v : ℝ × ℝ) :
    Finset Line := A.filter (fun l => ∃ E ∈ primitiveEdges A m l, F ∈ E ∧
      v ∈ lineVerts A l ∧ E ⊆ projectiveAt A m v)

private theorem lineVertex_facts {A : Finset Line} {l : Line} {v : ℝ × ℝ}
    (hl : l ∈ A) (ht : ∀ k ∈ A.erase l, crossL l k ≠ 0) (hv : v ∈ lineVerts A l) :
    v ∈ verts A ∧ evalL l v = 0 := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
  exact ⟨Finset.mem_image.mpr ⟨(l,k),Finset.mem_offDiag.mpr
    ⟨hl,Finset.mem_of_mem_erase hk,(Finset.ne_of_mem_erase hk).symm⟩,rfl⟩,
    evalL_interL_left (ht k hk)⟩

private theorem local_le_two {A F : Finset Line} {m : Line} (hm : m ∈ A)
    (hs : ∀ l ∈ A, (marks A l).Nonempty)
    (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0)
    {v : ℝ × ℝ} (hv : v ∈ verts A) (fv : F ∈ projectiveAt A m v)
    (hoff : ∃ h ∈ A, evalL h v ≠ 0) : (localSupports A m F v).card ≤ 2 := by
  rw [projectiveAt_eq_image hm] at fv
  obtain ⟨C,hC,sel⟩ := Finset.mem_image.mp fv
  have sub : localSupports A m F v ⊆ (walls A C).filter (fun l => evalL l v=0) := by
    intro l hl
    obtain ⟨hlA,E,hE,hF,hV,hboth⟩ := Finset.mem_filter.mp hl
    have ht (k : Line) (hk : k ∈ A.erase l) :=
      hnp l hlA k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
    have onL := (lineVertex_facts hlA ht hV).2
    obtain ⟨u,hu,rfl⟩ := (mem_primitiveEdges_iff hm hlA (hnz l hlA) ht (hs l hlA) E).mp hE
    exact Finset.mem_filter.mpr ⟨edge_support_is_local_wall hm hlA (hnz l hlA) ht hu onL hoff hC
      (sel.symm ▸ hF) hboth,onL⟩
  have v2 : 2 ≤ mult A v := by
    obtain ⟨⟨l,k⟩,hp,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hl,hk,ne⟩ := Finset.mem_offDiag.mp hp
    have h := hnp l hl k hk ne
    exact Finset.one_lt_card.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,evalL_interL_left h⟩,
      k,Finset.mem_filter.mpr ⟨hk,evalL_interL_right h⟩,ne⟩
  obtain ⟨hc,hx⟩ := Finset.mem_filter.mp hC
  have eq := two_incident_walls hc hx v2 hnz hnp
  exact (Finset.card_le_card sub).trans eq.le

theorem degree_le_corners {A F : Finset Line} {m : Line} (hm : m ∈ A)
    (hn : 14 ≤ A.card) (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0)
    (hcap : ∀ v ∈ verts A, mult A v ≤ 4) :
    faceDegree A m F ≤ (corners A m F).card := by
  let S := supports A m F
  let V := corners A m F
  have size (l : Line) (hl : l ∈ A) := five_marks_per_support hn hnz hnp hcap hl
  have hs (l : Line) (hl : l ∈ A) : (marks A l).Nonempty :=
    Finset.card_pos.mp (by have h := size l hl; omega)
  have er (l : Line) (hl : l ∈ A) : (A.erase l).Nonempty := by
    obtain ⟨u,hu⟩ := hs l hl
    obtain ⟨k,hk,_⟩ := Finset.mem_image.mp hu
    exact ⟨k,hk⟩
  have row (l : Line) (hl : l ∈ S) :
      2 ≤ (V.filter (fun v => l ∈ localSupports A m F v)).card := by
    obtain ⟨hlA,E,hE,hFE⟩ := Finset.mem_filter.mp hl
    have ht (k : Line) (hk : k ∈ A.erase l) :=
      hnp l hlA k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
    have h2 : 2 ≤ (marks A l).card := by have h := size l hlA; omega
    obtain ⟨v,hv,w,hw,ne,cv,cw⟩ := two_distinct_vertex_endpoints hm hlA (hnz l hlA) ht h2 hE
    have inc (p : ℝ × ℝ) (hp : p ∈ lineVerts A l) (c : E ⊆ projectiveAt A m p) :
        p ∈ V.filter (fun q => l ∈ localSupports A m F q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(lineVertex_facts hlA ht hp).1,c hFE⟩,
        Finset.mem_filter.mpr ⟨hlA,E,hE,hFE,hp,c⟩⟩
    exact Finset.one_lt_card.mpr ⟨v,inc v hv cv,w,inc w hw cw,ne⟩
  have column (v : ℝ × ℝ) (hv : v ∈ V) :
      (S.filter (fun l => l ∈ localSupports A m F v)).card ≤ 2 := by
    obtain ⟨hv0,fv⟩ := Finset.mem_filter.mp hv
    have off : ∃ l ∈ A, evalL l v ≠ 0 := by
      by_contra! all
      have e : mult A v = A.card := by unfold mult; rw [Finset.filter_true_of_mem all]
      have h := hcap v hv0
      omega
    apply (Finset.card_le_card (show S.filter (fun l => l ∈ localSupports A m F v) ⊆
      localSupports A m F v from fun _ h => (Finset.mem_filter.mp h).2)).trans
    exact local_le_two hm hs hnz hnp hv0 fv off
  have swap : (∑ l ∈ S, (V.filter (fun v => l ∈ localSupports A m F v)).card) =
      ∑ v ∈ V, (S.filter (fun l => l ∈ localSupports A m F v)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have lo := Finset.sum_le_sum row
  have hi := Finset.sum_le_sum column
  have e : faceDegree A m F = S.card := degree_eq_supporting_lines hm er hnz hnp F
  rw [Finset.sum_const, smul_eq_mul, swap] at lo
  rw [Finset.sum_const, smul_eq_mul] at hi
  change faceDegree A m F ≤ V.card
  omega

theorem degree_eq_corners {A F : Finset Line} {m : Line} (hm : m ∈ A)
    (hf : F ∈ ProjectiveFaceCount.representatives A m)
    (hn : 14 ≤ A.card) (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0)
    (hcap : ∀ v ∈ verts A, mult A v ≤ 4) :
    faceDegree A m F = (corners A m F).card := by
  have er (l : Line) (hl : l ∈ A) : (A.erase l).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hl]
    omega
  have total := sum_face_degrees hm er hnz hnp
  have count := weighted_corner_count hm (by omega) hnz hnp hcap (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at count
  rw [← Finset.mul_sum] at count
  have le (G : Finset Line) (_ : G ∈ ProjectiveFaceCount.representatives A m) :
      faceDegree A m G ≤ (corners A m G).card := degree_le_corners hm hn hnz hnp hcap
  by_contra ne
  have lt := lt_of_le_of_ne (le F hf) ne
  have bad := Finset.sum_lt_sum le ⟨F,hf,lt⟩
  omega

end
end OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveCornerDegree
