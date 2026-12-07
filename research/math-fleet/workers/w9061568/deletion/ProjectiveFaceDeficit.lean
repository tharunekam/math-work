import ProjectiveFaceLowerBound

namespace OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveFaceDeficit
open OMA.P_Erdos101_erdos_101_R22_H1
open ProjectiveFaceCount ProjectiveLineEdges ProjectiveFaceDegrees ProjectiveFaceLowerBound
noncomputable section
open scoped Classical Finset BigOperators

def faceDeficit (A : Finset Line) (m : Line) : ℕ :=
  ∑ F ∈ representatives A m, (faceDegree A m F - 3)

def vertexCount (A : Finset Line) (k : ℕ) : ℕ :=
  ((verts A).filter (fun v => mult A v = k)).card

theorem five_marks_per_support {A : Finset Line} (hn : 14 ≤ A.card)
    (hnt : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0)
    (hcap : ∀ v ∈ verts A, mult A v ≤ 4) {l : Line} (hl : l ∈ A) :
    5 ≤ (marks A l).card := by
  let T := marks A l
  let fiber (u : ℝ) := (A.erase l).filter (fun k => interParam l k = u)
  have ht (k : Line) (hk : k ∈ A.erase l) :=
    hnp l hl k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
  have cap (u : ℝ) (hu : u ∈ T) : (fiber u).card ≤ 3 := by
    have hv : linePt l u ∈ verts A := by
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hu
      rw [linePt_interParam (hnt l hl) (ht k hk)]
      exact Finset.mem_image.mpr ⟨(l,k),Finset.mem_offDiag.mpr
        ⟨hl,Finset.mem_of_mem_erase hk,(Finset.ne_of_mem_erase hk).symm⟩,rfl⟩
    have sub : insert l (fiber u) ⊆ A.filter (fun h => evalL h (linePt l u)=0) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with heq | hk
      · subst k
        exact Finset.mem_filter.mpr ⟨hl,evalL_linePt_self (hnt l hl) u⟩
      · obtain ⟨hk0,eq⟩ := Finset.mem_filter.mp hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hk0,?_⟩
        rw [evalL_linePt_eq_mul_sub (ht k hk0),eq,sub_self,zero_mul]
    have no : l ∉ fiber u := fun h => (Finset.ne_of_mem_erase (Finset.mem_filter.mp h).1) rfl
    have h := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem no] at h
    change (fiber u).card + 1 ≤ mult A (linePt l u) at h
    have bound := hcap _ hv
    omega
  have count : (∑ u ∈ T, (fiber u).card) = (A.erase l).card :=
    (Finset.card_eq_sum_card_image (interParam l) (A.erase l)).symm
  have lim := Finset.sum_le_sum cap
  rw [count, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hl] at lim
  change 5 ≤ T.card
  omega

theorem deficit_plus_three_faces {A : Finset Line} {m : Line} (hm : m ∈ A)
    (hs : ∀ l ∈ A, 2 ≤ (marks A l).card)
    (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0) :
    faceDeficit A m + 3 * (representatives A m).card = 2 * ∑ v ∈ verts A, mult A v := by
  have hsize (l : Line) (hl : l ∈ A) : (A.erase l).Nonempty := by
    have hn := hs l hl
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0 < (marks A l).card)
    obtain ⟨k,hk,_⟩ := Finset.mem_image.mp hu
    exact ⟨k,hk⟩
  rw [← sum_face_degrees hm hsize hnz hnp]
  unfold faceDeficit
  calc
    _ = ∑ F ∈ representatives A m, ((faceDegree A m F - 3) + 3) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm 3]
    _ = _ := Finset.sum_congr rfl (fun F hf =>
      Nat.sub_add_cancel (three_le_face_degree hm hf hs hnz hnp))

private theorem vertex_lower {A : Finset Line} (hnp : ∀ l ∈ A, ∀ k ∈ A,
    l ≠ k → crossL l k ≠ 0) {v : ℝ × ℝ} (hv : v ∈ verts A) : 2 ≤ mult A v := by
  obtain ⟨⟨l,k⟩, hp, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hl,hk,hne⟩ := Finset.mem_offDiag.mp hp
  have cross := hnp l hl k hk hne
  exact Finset.one_lt_card.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,evalL_interL_left cross⟩,
    k,Finset.mem_filter.mpr ⟨hk,evalL_interL_right cross⟩,hne⟩

theorem sum_by_multiplicity {A : Finset Line} (hnp : ∀ l ∈ A, ∀ k ∈ A,
    l ≠ k → crossL l k ≠ 0) (hcap : ∀ v ∈ verts A, mult A v ≤ 4) (f : ℕ → ℕ) :
    (∑ v ∈ verts A, f (mult A v)) = vertexCount A 2 * f 2 +
      vertexCount A 3 * f 3 + vertexCount A 4 * f 4 := by
  have c (k : ℕ) : (∑ v ∈ verts A, if mult A v = k then f k else 0) =
      vertexCount A k * f k := by
    rw [← Finset.sum_filter]
    simp [vertexCount]
  rw [← c 2, ← c 3, ← c 4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have lo := vertex_lower hnp hv
  have hi := hcap v hv
  have h : mult A v = 2 ∨ mult A v = 3 ∨ mult A v = 4 := by omega
  rcases h with h | h | h <;> simp [h]

theorem exact_deficit {A : Finset Line} {m : Line} (hm : m ∈ A)
    (hn : 14 ≤ A.card) (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0)
    (hcap : ∀ v ∈ verts A, mult A v ≤ 4) :
    faceDeficit A m + vertexCount A 4 + 3 = vertexCount A 2 := by
  have hs (l : Line) (hl : l ∈ A) : 2 ≤ (marks A l).card := by
    have h := five_marks_per_support hn hnz hnp hcap hl
    omega
  have hd := deficit_plus_three_faces hm hs hnz hnp
  have hf := card_representatives hm hnz hnp
  have sumE := sum_by_multiplicity hnp hcap (fun k => k)
  have sumF := sum_by_multiplicity hnp hcap (fun k => k-1)
  omega

theorem pair_incidence {A : Finset Line}
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0) :
    A.card * (A.card - 1) = ∑ v ∈ verts A, mult A v * (mult A v - 1) := by
  let p (z : Line × Line) := interL z.1 z.2
  let I (v : ℝ × ℝ) := A.filter (fun h => evalL h v = 0)
  have fiber (v : ℝ × ℝ) : A.offDiag.filter (fun z => p z = v) = (I v).offDiag := by
    ext ⟨l,k⟩
    simp only [Finset.mem_filter,Finset.mem_offDiag,I,p]
    constructor
    · rintro ⟨⟨hl,hk,ne⟩,rfl⟩
      have h := hnp l hl k hk ne
      exact ⟨⟨hl,evalL_interL_left h⟩, ⟨hk,evalL_interL_right h⟩, ne⟩
    · rintro ⟨⟨hl,hl0⟩,⟨hk,hk0⟩,ne⟩
      exact ⟨⟨hl,hk,ne⟩, (eq_interL_of_evalL_zero (hnp l hl k hk ne) hl0 hk0).symm⟩
  calc
    _ = A.offDiag.card := by rw [Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]
    _ = ∑ v ∈ verts A, (A.offDiag.filter (fun z => p z = v)).card :=
      Finset.card_eq_sum_card_image p A.offDiag
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [fiber, Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]
      rfl

theorem chamber_and_pair_identities {A : Finset Line} {m : Line} (hm : m ∈ A)
    (hn : 14 ≤ A.card) (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0)
    (hcap : ∀ v ∈ verts A, mult A v ≤ 4) :
    (representatives A m).card = 4 * vertexCount A 4 + faceDeficit A m + 2 * vertexCount A 3 + 4 ∧
    A.card * (A.card - 1) = 14 * vertexCount A 4 + 2 * faceDeficit A m + 6 * vertexCount A 3 + 6 := by
  have hd := exact_deficit hm hn hnz hnp hcap
  have hf := card_representatives hm hnz hnp
  have hfs := sum_by_multiplicity hnp hcap (fun k => k-1)
  have hp := pair_incidence hnp
  have hps := sum_by_multiplicity hnp hcap (fun k => k*(k-1))
  constructor <;> omega

end
end OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveFaceDeficit
