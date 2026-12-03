import Mathlib

namespace W01Tensor

open Submodule Module

abbrev Cell := Fin 4 × Fin 4

def P : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,1,1,1; 1,-1,1,-1; 1,1,-1,-1; 1,-1,-1,1]

def Q : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,-1,-1,0; 1,1,0,1; 1,0,1,-1; 0,-1,1,1]

def red (c r : Cell) : ℤ := if c.2 = r.2 then P r.1 c.1 else 0

def blue (c r : Cell) : ℤ := if c.1 = r.1 then Q r.2 c.2 else 0

def selected (pick : Cell → Bool × Cell) : Matrix Cell Cell ℤ :=
  fun r j => if (pick j).1 then red (pick j).2 r else blue (pick j).2 r

private def redGen (b : Fin 4) (r : Cell) : ZMod 2 := if b = r.2 then 1 else 0

private def blueGen (i : Fin 4 × Fin 2) (r : Cell) : ZMod 3 :=
  (blue (i.1, i.2.castLE (by decide)) r : ZMod 3)

private def alpha : Fin 4 → ZMod 3 := ![1,0,1,2]
private def beta : Fin 4 → ZMod 3 := ![0,1,2,2]

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem red_eq_gen : ∀ c r : Cell, (red c r : ZMod 2) = redGen c.2 r := by decide

private theorem blue_eq_gen : ∀ c r : Cell,
    (blue c r : ZMod 3) =
      alpha c.2 * blueGen (c.1,0) r + beta c.2 * blueGen (c.1,1) r := by decide

private theorem count_bound {K V J G : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype J] [Fintype G] (v : J → V) (g : G → V)
    (hv : LinearIndependent K v) (hg : ∀ i, v i ∈ span K (Set.range g)) :
    Fintype.card J ≤ Fintype.card G := by
  classical
  calc
    Fintype.card J = finrank K (span K (Set.range v)) := (finrank_span_eq_card hv).symm
    _ ≤ finrank K (span K (Set.range g)) := Submodule.finrank_mono <| span_le.mpr (by
      rintro x ⟨i, rfl⟩
      exact hg i)
    _ ≤ Fintype.card G := finrank_range_le_card g

private theorem mod_indep {p : ℕ} [Fact p.Prime] (M : Matrix Cell Cell ℤ)
    (h : IsUnit M.det) : LinearIndependent (ZMod p) ((Int.castRingHom (ZMod p)).mapMatrix M).col := by
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  rw [← RingHom.map_det]
  exact (h.map (Int.castRingHom (ZMod p))).ne_zero

/-- Every ordered choice of sixteen columns from the displayed 16-by-32 matrix has nonunit determinant. -/
theorem no_unit_minor (pick : Cell → Bool × Cell) : ¬ IsUnit (selected pick).det := by
  classical
  intro h
  let pred : Cell → Prop := fun j => (pick j).1 = true
  have hred : Fintype.card {j // pred j} ≤ 4 := by
    let M := (Int.castRingHom (ZMod 2)).mapMatrix (selected pick)
    have hi : LinearIndependent (ZMod 2) (M.col ∘ (Subtype.val : {j // pred j} → Cell)) :=
      (mod_indep (p := 2) _ h).comp _ Subtype.val_injective
    apply (count_bound _ redGen hi _).trans_eq (Fintype.card_fin 4)
    intro j
    have hj : (pick j.val).1 = true := j.property
    have he : M.col j.val = redGen (pick j.val).2.2 := by
      funext r
      change ((if (pick j.val).1 then red (pick j.val).2 r else blue (pick j.val).2 r : ℤ) : ZMod 2) = _
      simp only [hj, if_true]
      exact red_eq_gen _ _
    rw [Function.comp_apply, he]
    exact subset_span (Set.mem_range_self _)
  have hblue : Fintype.card {j // ¬pred j} ≤ 8 := by
    let M := (Int.castRingHom (ZMod 3)).mapMatrix (selected pick)
    have hi : LinearIndependent (ZMod 3) (M.col ∘ (Subtype.val : {j // ¬pred j} → Cell)) :=
      (mod_indep (p := 3) _ h).comp _ Subtype.val_injective
    apply (count_bound _ blueGen hi _).trans_eq (by decide)
    intro j
    have hj : (pick j.val).1 = false := Bool.eq_false_iff.mpr j.property
    let c := (pick j.val).2
    have he : M.col j.val = alpha c.2 • blueGen (c.1,0) + beta c.2 • blueGen (c.1,1) := by
      funext r
      change ((if (pick j.val).1 then red c r else blue c r : ℤ) : ZMod 3) = _
      simp only [hj, Bool.false_eq_true, if_false]
      exact blue_eq_gen _ _
    rw [Function.comp_apply, he]
    exact add_mem (smul_mem _ _ (subset_span (Set.mem_range_self _)))
      (smul_mem _ _ (subset_span (Set.mem_range_self _)))
  rw [Fintype.card_subtype_compl pred] at hblue
  have hh : Fintype.card Cell = 16 := by decide
  omega

#print axioms no_unit_minor
end W01Tensor
