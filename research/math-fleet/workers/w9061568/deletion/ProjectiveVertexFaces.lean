import ProjectiveFaceCount
import WallCuts

/-! Quotient affine chamber names by opposite sign, and transport the
actual topological chamber incidence at a finite point to these names. -/
namespace OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveVertexFaces
open OMA.P_Erdos101_erdos_101_R22_H1
open ProjectiveFaceCount
noncomputable section
open scoped Classical Finset

def selected (A : Finset Line) (m : Line) (C : Finset Line) : Finset Line :=
  if C ∈ removed A m then A \ C else C

private theorem selected_when_removed {A C : Finset Line} {m : Line} (h : C ∈ removed A m) :
    selected A m C = A \ C := by simp [selected, h]

private theorem selected_when_kept {A C : Finset Line} {m : Line} (h : C ∉ removed A m) :
    selected A m C = C := by simp [selected, h]

private theorem double_compl {A C : Finset Line} (hC : C ⊆ A) :
    A \ (A \ C) = C := by
  ext l
  simp only [Finset.mem_sdiff]
  constructor
  · tauto
  · intro hl
    exact ⟨hC hl, fun h => h.2 hl⟩

private theorem chamber_subset {A C : Finset Line} (hc : C ∈ chambers A) : C ⊆ A :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hc).1

theorem selected_mem {A C : Finset Line} {m : Line} (hm : m ∈ A)
    (hc : C ∈ chambers A) : selected A m C ∈ representatives A m := by
  by_cases hr : C ∈ removed A m
  · have h := Finset.mem_filter.mp hr
    have hm' : m ∈ A \ C := Finset.mem_sdiff.mpr ⟨hm, h.2⟩
    rw [selected_when_removed hr]
    exact Finset.mem_sdiff.mpr ⟨asymp_subset_chambers A (opposite_asymp h.1),
      fun hbad => (Finset.mem_filter.mp hbad).2 hm'⟩
  · rw [selected_when_kept hr]
    exact Finset.mem_sdiff.mpr ⟨hc, hr⟩

theorem selected_of_rep {A C : Finset Line} {m : Line}
    (hr : C ∈ representatives A m) : selected A m C = C :=
  selected_when_kept (Finset.mem_sdiff.mp hr).2

theorem selected_opposite {A C : Finset Line} {m : Line} (hm : m ∈ A)
    (hc : C ∈ chambers A) (ho : A \ C ∈ chambers A) :
    selected A m (A \ C) = selected A m C := by
  have ha := asymp_iff_both_chambers.mpr ⟨hc, ho⟩
  by_cases h : m ∈ C
  · have hm' : m ∉ A \ C := fun H => (Finset.mem_sdiff.mp H).2 h
    have hr' : A \ C ∈ removed A m := Finset.mem_filter.mpr ⟨opposite_asymp ha, hm'⟩
    have hr : C ∉ removed A m := fun H => (Finset.mem_filter.mp H).2 h
    simp only [selected_when_removed hr', selected_when_kept hr, double_compl (chamber_subset hc)]
  · have hr : C ∈ removed A m := Finset.mem_filter.mpr ⟨ha, h⟩
    have hm' : m ∈ A \ C := Finset.mem_sdiff.mpr ⟨hm, h⟩
    have hr' : A \ C ∉ removed A m := fun H => (Finset.mem_filter.mp H).2 hm'
    simp only [selected_when_kept hr', selected_when_removed hr]

def affineAt (A : Finset Line) (x : ℝ × ℝ) : Finset (Finset Line) :=
  (chambers A).filter (fun C => x ∈ closure {p | inReg A C p})

def projectiveAt (A : Finset Line) (m : Line) (x : ℝ × ℝ) : Finset (Finset Line) :=
  (representatives A m).filter (fun F => F ∈ affineAt A x ∨ A \ F ∈ affineAt A x)

/-- When some line misses the point, opposite chambers cannot both
contain it in their affine closures. -/
theorem opposite_not_at {A C : Finset Line} {x : ℝ × ℝ}
    (hoff : ∃ l ∈ A, evalL l x ≠ 0) (hc : C ∈ affineAt A x) :
    A \ C ∉ affineAt A x := by
  intro ho
  obtain ⟨l, hl, hne⟩ := hoff
  obtain ⟨hC, hx⟩ := Finset.mem_filter.mp hc
  obtain ⟨hO, hy⟩ := Finset.mem_filter.mp ho
  have h₁ := (WallCuts.closure_iff_weak hC).mp hx l hl
  have h₂ := (WallCuts.closure_iff_weak hO).mp hy l hl
  apply hne
  by_cases h : l ∈ C <;> simp [sgnC, h, hl] at h₁ h₂ <;> linarith

theorem selected_injective_at {A : Finset Line} {m : Line} {x : ℝ × ℝ}
    (hoff : ∃ l ∈ A, evalL l x ≠ 0) :
    Set.InjOn (selected A m) (affineAt A x : Set (Finset Line)) := by
  intro C hc D hd heq
  change C ∈ affineAt A x at hc
  change D ∈ affineAt A x at hd
  by_cases hC : C ∈ removed A m <;> by_cases hD : D ∈ removed A m
  · simp only [selected_when_removed hC, selected_when_removed hD] at heq
    have h := congrArg (fun U : Finset Line => A \ U) heq
    change A \ (A \ C) = A \ (A \ D) at h
    rw [double_compl (chamber_subset (Finset.mem_filter.mp hc).1),
      double_compl (chamber_subset (Finset.mem_filter.mp hd).1)] at h
    exact h
  · simp only [selected_when_removed hC, selected_when_kept hD] at heq
    exact False.elim (opposite_not_at hoff hc (heq.symm ▸ hd))
  · simp only [selected_when_kept hC, selected_when_removed hD] at heq
    exact False.elim (opposite_not_at hoff hd (heq ▸ hc))
  · simpa only [selected_when_kept hC, selected_when_kept hD] using heq

theorem projectiveAt_eq_image {A : Finset Line} {m : Line} (hm : m ∈ A) (x : ℝ × ℝ) :
    projectiveAt A m x = (affineAt A x).image (selected A m) := by
  ext F
  constructor
  · intro hF
    obtain ⟨hr, h | h⟩ := Finset.mem_filter.mp hF
    · exact Finset.mem_image.mpr ⟨F, h, selected_of_rep hr⟩
    · have hf := (Finset.mem_sdiff.mp hr).1
      have ho := (Finset.mem_filter.mp h).1
      exact Finset.mem_image.mpr ⟨A \ F, h, (selected_opposite hm hf ho).trans (selected_of_rep hr)⟩
  · intro hF
    obtain ⟨C, hc, rfl⟩ := Finset.mem_image.mp hF
    have hC := (Finset.mem_filter.mp hc).1
    refine Finset.mem_filter.mpr ⟨selected_mem hm hC, ?_⟩
    by_cases h : C ∈ removed A m
    · right
      simpa only [selected_when_removed h, double_compl (chamber_subset hC)] using hc
    · left
      simpa only [selected_when_kept h] using hc

theorem card_projectiveAt {A : Finset Line} {m : Line} {x : ℝ × ℝ}
    (hm : m ∈ A) (hoff : ∃ l ∈ A, evalL l x ≠ 0)
    (hi : (WallCuts.incident A x).Nonempty)
    (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0) :
    (projectiveAt A m x).card = 2 * mult A x := by
  rw [projectiveAt_eq_image hm, Finset.card_image_of_injOn (selected_injective_at hoff)]
  exact WallCuts.incident_chamber_count hi hnz hnp

end
end OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveVertexFaces
