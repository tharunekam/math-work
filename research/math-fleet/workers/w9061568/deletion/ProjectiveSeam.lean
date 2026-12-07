import ProjectiveVertexFaces

/-! The two affine tails of a supporting projective line form one edge.
Crossing the affine chart seam reverses every sign, including the recorded
choice of side. Both representatives therefore match across infinity. -/
namespace OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveSeam
open OMA.P_Erdos101_erdos_101_R22_H1
open WallCuts ProjectiveVertexFaces
noncomputable section
open scoped Classical Finset

theorem exists_tail_bounds (A : Finset Line) (l : Line) :
    ∃ a b : ℝ, a < b ∧ ∀ h ∈ A.erase l, a < interParam l h ∧ interParam l h < b := by
  let T := insert (0 : ℝ) ((A.erase l).image (interParam l))
  have hz : 0 ∈ T := Finset.mem_insert_self _ _
  have hne : T.Nonempty := ⟨0, hz⟩
  refine ⟨T.min' hne - 1, T.max' hne + 1, ?_, ?_⟩
  · linarith [Finset.min'_le T 0 hz, Finset.le_max' T 0 hz]
  · intro h hh
    have hm : interParam l h ∈ T := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨h, hh, rfl⟩)
    constructor <;> linarith [Finset.min'_le T _ hm, Finset.le_max' T _ hm]

theorem opposite_tail_patterns {A : Finset Line} {l : Line} (hl : l ∈ A)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) {a b : ℝ} (hab : a < b)
    (hencl : ∀ h ∈ A.erase l, a < interParam l h ∧ interParam l h < b) (side : Bool) :
    A \ pattern A l (linePt l b) side = pattern A l (linePt l a) (!side) := by
  ext h
  by_cases heq : h = l
  · subst h
    cases side <;> simp [pattern, positiveOthers, hl]
  · by_cases ha : h ∈ A
    · have hh := Finset.mem_erase.mpr ⟨heq, ha⟩
      have H := hencl h hh
      have hc := (crosses_iff hh (ht h hh) hab H.1.ne H.2.ne' side).mpr H
      simpa only [Finset.mem_sdiff, ha, true_and, mem_other hh] using hc.symm
    · cases side <;> simp [pattern, positiveOthers, ha, heq]

private theorem tail_regular {A : Finset Line} {l : Line}
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) {u : ℝ}
    (hreg : ∀ h ∈ A.erase l, u ≠ interParam l h) :
    ∀ h ∈ A.erase l, evalL h (linePt l u) ≠ 0 := by
  intro h hh
  rw [evalL_linePt_eq_mul_sub (ht h hh)]
  exact mul_ne_zero (sub_ne_zero.mpr (hreg h hh)) (ht h hh)

theorem selected_tail_chambers {A : Finset Line} {l m : Line}
    (hm : m ∈ A) (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) {a b : ℝ} (hab : a < b)
    (hencl : ∀ h ∈ A.erase l, a < interParam l h ∧ interParam l h < b) (side : Bool) :
    selected A m (pattern A l (linePt l a) (!side)) =
      selected A m (pattern A l (linePt l b) side) := by
  have ha := tail_regular ht (fun h hh => (hencl h hh).1.ne)
  have hb := tail_regular ht (fun h hh => (hencl h hh).2.ne')
  have left := realized hl hn (linePt l a) (evalL_linePt_self hn a) ha (!side)
  have right := realized hl hn (linePt l b) (evalL_linePt_self hn b) hb side
  rw [← opposite_tail_patterns hl ht hab hencl side] at left ⊢
  exact selected_opposite hm right left

end
end OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveSeam
