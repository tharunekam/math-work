import ProjectiveFaceDeficit

/-! Weighted vertex–face incidences for actual projective chamber closures. -/
namespace OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveCornerCounts
open OMA.P_Erdos101_erdos_101_R22_H1
open ProjectiveFaceCount ProjectiveVertexFaces ProjectiveFaceDeficit
noncomputable section
open scoped Classical Finset BigOperators

def corners (A : Finset Line) (m : Line) (F : Finset Line) : Finset (ℝ × ℝ) :=
  (verts A).filter (fun v => F ∈ projectiveAt A m v)

theorem weighted_corner_count {A : Finset Line} {m : Line} (hm : m ∈ A)
    (hn : 5 ≤ A.card) (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0)
    (hcap : ∀ v ∈ verts A, mult A v ≤ 4) (weight : (ℝ × ℝ) → ℕ) :
    (∑ F ∈ representatives A m, ∑ v ∈ corners A m F, weight v) =
      ∑ v ∈ verts A, 2 * mult A v * weight v := by
  simp only [corners, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  have missing : ∃ l ∈ A, evalL l v ≠ 0 := by
    by_contra! hall
    have all : mult A v = A.card := by
      unfold mult
      rw [Finset.filter_true_of_mem hall]
    have bound := hcap v hv
    omega
  obtain ⟨⟨l,k⟩,hp,ev⟩ := Finset.mem_image.mp hv
  obtain ⟨hl,hk,ne⟩ := Finset.mem_offDiag.mp hp
  have hi : (WallCuts.incident A v).Nonempty := by
    refine ⟨l,Finset.mem_filter.mpr ⟨hl,?_⟩⟩
    rw [← ev]
    exact evalL_interL_left (hnp l hl k hk ne)
  have sub : projectiveAt A m v ⊆ representatives A m := Finset.filter_subset _ _
  have eq : (representatives A m).filter (fun F => F ∈ projectiveAt A m v) = projectiveAt A m v := by
    ext F
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨sub h,h⟩⟩
  rw [← Finset.sum_filter, eq, Finset.sum_const, smul_eq_mul,
    card_projectiveAt hm missing hi hnz hnp]

theorem corners_of_order {A : Finset Line} {m : Line} (hm : m ∈ A)
    (hn : 5 ≤ A.card) (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0)
    (hcap : ∀ v ∈ verts A, mult A v ≤ 4) (k : ℕ) :
    (∑ F ∈ representatives A m, ((corners A m F).filter (fun v => mult A v = k)).card) =
      vertexCount A k * (2*k) := by
  let w (v : ℝ × ℝ) : ℕ := if mult A v = k then 1 else 0
  have h := weighted_corner_count hm hn hnz hnp hcap w
  calc
    _ = ∑ F ∈ representatives A m, ∑ v ∈ corners A m F, w v := by
      apply Finset.sum_congr rfl
      intro F _
      rw [Finset.card_filter]
    _ = ∑ v ∈ verts A, 2 * mult A v * w v := h
    _ = ∑ v ∈ verts A, if mult A v = k then 2*k else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases eq : mult A v = k <;> simp [w,eq]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [vertexCount]

end
end OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveCornerCounts
