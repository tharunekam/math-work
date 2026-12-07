import ProjectiveLineEdges

/-! Edge incidences and Euler's identity for the finite projective arrangement. -/
namespace OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveEuler
open OMA.P_Erdos101_erdos_101_R22_H1
open WallCuts ProjectiveVertexFaces ProjectiveSeam ProjectiveLineEdges
noncomputable section
open scoped Classical Finset BigOperators

private theorem at_regular {A : Finset Line} {l : Line} (hl : l ∈ A)
    (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0) (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0)
    {u : ℝ} (hu : u ∉ marks A l) :
    affineAt A (linePt l u) =
      {pattern A l (linePt l u) true, pattern A l (linePt l u) false} := by
  have reg (h : Line) (hh : h ∈ A.erase l) : evalL h (linePt l u) ≠ 0 := by
    have hne : u ≠ interParam l h := fun eq => hu (Finset.mem_image.mpr ⟨h,hh,eq.symm⟩)
    rw [evalL_linePt_eq_mul_sub (ht h hh)]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (ht h hh)
  have here (s : Bool) : pattern A l (linePt l u) s ∈ affineAt A (linePt l u) := by
    have hc := realized hl hn _ (evalL_linePt_self hn u) reg s
    refine Finset.mem_filter.mpr ⟨hc, (closure_iff_weak hc).mpr ?_⟩
    intro h hh
    by_cases eq : h = l
    · subst h
      rw [evalL_linePt_self hn u, mul_zero]
    · have hi := Finset.mem_erase.mpr ⟨eq,hh⟩
      by_cases hp : 0 < evalL h (linePt l u)
      · rw [sgnC_mem ((mem_other hi _ s).mpr hp), one_mul]
        exact hp.le
      · have no : h ∉ pattern A l (linePt l u) s := fun hmem => hp ((mem_other hi _ s).mp hmem)
        rw [sgnC_notMem no, neg_one_mul]
        linarith [le_of_not_gt hp]
  ext C
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨hc,hx⟩ := Finset.mem_filter.mp h
    exact only_two_at_regular hc hx reg
  · rintro (rfl | rfl)
    · exact here true
    · exact here false

theorem incident_faces_at_regular {A : Finset Line} {l m : Line} (hm : m ∈ A)
    (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) {u : ℝ} (hu : u ∉ marks A l) :
    projectiveAt A m (linePt l u) = edgePair A m l u := by
  rw [projectiveAt_eq_image hm, at_regular hl hn ht hu, Finset.image_insert, Finset.image_singleton]
  rfl

theorem two_faces_of_regular_edge {A : Finset Line} {m l : Line} (hm : m ∈ A)
    (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0) (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0)
    (hne : (A.erase l).Nonempty) {u : ℝ} (hu : u ∉ marks A l) :
    (edgePair A m l u).card = 2 := by
  obtain ⟨k, hk⟩ := hne
  have reg : evalL k (linePt l u) ≠ 0 := by
    have hne' : u ≠ interParam l k := fun eq => hu (Finset.mem_image.mpr ⟨k,hk,eq.symm⟩)
    rw [evalL_linePt_eq_mul_sub (ht k hk)]
    exact mul_ne_zero (sub_ne_zero.mpr hne') (ht k hk)
  have hoff : ∃ h ∈ A, evalL h (linePt l u) ≠ 0 := ⟨k, Finset.mem_of_mem_erase hk, reg⟩
  have distinct : pattern A l (linePt l u) true ≠ pattern A l (linePt l u) false := by
    intro eq
    have h := Finset.ext_iff.mp eq l
    simp [pattern, positiveOthers] at h
  rw [← incident_faces_at_regular hm hl hn ht hu, projectiveAt_eq_image hm,
    Finset.card_image_of_injOn (selected_injective_at hoff), at_regular hl hn ht hu,
    Finset.card_pair distinct]

theorem two_faces_per_primitive_edge {A : Finset Line} {m l : Line} (hm : m ∈ A)
    (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) (hne : (A.erase l).Nonempty)
    {E : Finset (Finset Line)} (hE : E ∈ primitiveEdges A m l) : E.card = 2 := by
  obtain ⟨k,hk⟩ := hne
  have hmarks : (marks A l).Nonempty := ⟨interParam l k, Finset.mem_image.mpr ⟨k,hk,rfl⟩⟩
  obtain ⟨u,hu,rfl⟩ := (mem_primitiveEdges_iff hm hl hn ht hmarks _).mp hE
  exact two_faces_of_regular_edge hm hl hn ht ⟨k,hk⟩ hu

/-- Public version of the vertex double count inside the upstream
sum_walls_eq proof (Erdos101.erdos_101.R22.H1.lean, lines 650–669). -/
theorem sum_line_vertices (𝒜 : Finset Line)
    (hnp : ∀ l ∈ 𝒜, ∀ k ∈ 𝒜, l ≠ k → crossL l k ≠ 0) :
    ∑ ℓ ∈ 𝒜, (lineVerts 𝒜 ℓ).card = ∑ v ∈ verts 𝒜, mult 𝒜 v := by
  have h1 : ∀ ℓ ∈ 𝒜, (lineVerts 𝒜 ℓ).card =
      ∑ v ∈ verts 𝒜, if evalL ℓ v = 0 then 1 else 0 := by
    intro ℓ hℓ
    rw [← Finset.card_filter]
    congr 1; ext v
    simp only [lineVerts, verts, Finset.mem_image, Finset.mem_filter, Finset.mem_erase, Finset.mem_offDiag]
    constructor
    · rintro ⟨ℓ', ⟨hne, hℓ'A⟩, rfl⟩
      exact ⟨⟨(ℓ, ℓ'), ⟨hℓ, hℓ'A, hne.symm⟩, rfl⟩,
        evalL_interL_left (hnp ℓ hℓ ℓ' hℓ'A hne.symm)⟩
    · rintro ⟨⟨⟨m1, m2⟩, ⟨hm1, hm2, hne⟩, rfl⟩, heval⟩
      have hm10 := evalL_interL_left (hnp m1 hm1 m2 hm2 hne)
      have hm20 := evalL_interL_right (hnp m1 hm1 m2 hm2 hne)
      by_cases h1 : ℓ = m1
      · exact ⟨m2, ⟨h1 ▸ hne.symm, hm2⟩, by rw [h1]⟩
      · exact ⟨m1, ⟨Ne.symm h1, hm1⟩,
          (eq_interL_of_evalL_zero (hnp ℓ hℓ m1 hm1 h1) heval hm10).symm⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _; rw [mult, Finset.card_filter]

theorem sum_primitive_edges (A : Finset Line) {m : Line} (hm : m ∈ A)
    (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0) :
    ∑ l ∈ A, (primitiveEdges A m l).card = ∑ v ∈ verts A, mult A v := by
  rw [← sum_line_vertices A hnp]
  apply Finset.sum_congr rfl
  intro l hl
  exact edge_count_eq_vertex_count hm hl (hnz l hl)
    (fun k hk => hnp l hl k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm)

theorem projective_euler (A : Finset Line) {m : Line} (hm : m ∈ A)
    (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0) :
    (ProjectiveFaceCount.representatives A m).card + (verts A).card =
      1 + ∑ l ∈ A, (primitiveEdges A m l).card := by
  have pos (v : ℝ × ℝ) (hv : v ∈ verts A) : 0 < mult A v := by
    obtain ⟨⟨l,k⟩, hp, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hl,hk,hne⟩ := Finset.mem_offDiag.mp hp
    exact Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, evalL_interL_left (hnp l hl k hk hne)⟩⟩
  have add_one : (∑ v ∈ verts A, (mult A v - 1)) + (verts A).card =
      ∑ v ∈ verts A, mult A v := by
    calc
      _ = (∑ v ∈ verts A, (mult A v - 1)) + ∑ _v ∈ verts A, (1 : ℕ) := by simp
      _ = ∑ v ∈ verts A, ((mult A v - 1) + 1) := (Finset.sum_add_distrib).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v hv
        have hp := pos v hv
        omega
  rw [ProjectiveFaceCount.card_representatives hm hnz hnp, sum_primitive_edges A hm hnz hnp]
  omega

end
end OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveEuler
