import AngularSumsets
import ConsecutiveGridPacking

namespace Erdos132.AngularDifferenceBudget

open Finset
open scoped Classical Pointwise

noncomputable def chord (r s : ℝ) (z : Real.Angle) : ℝ :=
  r^2+s^2-2*r*s*Real.Angle.cos z

/-- For fixed positive radii, a squared chord determines its signed
angular displacement up to negation. -/
theorem chord_equal {r s : ℝ} (hr : 0<r) (hs : 0<s) {z w : Real.Angle}
    (h : chord r s z=chord r s w) : z=w ∨ z= -w := by
  apply Real.Angle.cos_eq_iff_eq_or_eq_neg.mp
  have coeff : 2*r*s≠0 := mul_ne_zero (mul_ne_zero (by norm_num) hr.ne') hs.ne'
  apply mul_left_cancel₀ coeff
  dsimp [chord] at h
  linarith only [h]

/-- All nonzero displacements in a block have a label in K. The zero
phase itself contributes at most one additional element. -/
theorem one_block (D : Finset Real.Angle) (K : Finset ℝ) {r s : ℝ} (hr : 0<r) (hs : 0<s)
    (label : ∀ z∈D, z≠0 → chord r s z∈K) : D.card≤2*K.card+1 := by
  classical
  let S := D.erase 0
  have bounded : S.card≤2*K.card := by
    apply Erdos132.ConsecutiveGridPacking.two_to_one S K (chord r s)
    · intro z hz
      exact label z (mem_erase.mp hz).2 (mem_erase.mp hz).1
    · intro d hd
      let F := S.filter (fun z => chord r s z=d)
      change F.card≤2
      by_cases nonempty : F.Nonempty
      · obtain ⟨w,hw⟩ := nonempty
        have sub : F ⊆ {w,-w} := by
          intro z hz
          rcases chord_equal hr hs ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) with plus|minus
          · simp [plus]
          · simp [minus]
        have bound := card_le_card sub
        have cap := card_insert_le w ({-w} : Finset Real.Angle)
        simp only [card_singleton] at cap
        omega
      · simp [not_nonempty_iff_eq_empty.mp nonempty]
  have all : D ⊆ insert 0 S := by
    intro z hz
    by_cases e : z=0
    · simp [e]
    · exact mem_insert_of_mem (mem_erase.mpr ⟨e,hz⟩)
  exact (card_le_card all).trans ((card_insert_le _ _).trans (Nat.add_le_add_right bounded _))

/-- Measure all ordered radius blocks independently, then sum. The set
of all physical directions has a difference set of size at most
L²(2K+1) when only K positive squared lengths occur. -/
theorem union_difference {ι : Type*} (layers : Finset ι) (angles : ι → Finset Real.Angle)
    (radius : ι → ℝ) (K : Finset ℝ)
    (pos : ∀ i∈layers, 0<radius i)
    (spectrum : ∀ i∈layers, ∀ j∈layers, ∀ z∈(angles i-angles j),
      z≠0 → chord (radius i) (radius j) z∈K) :
    ((layers.biUnion angles)-(layers.biUnion angles)).card ≤ layers.card^2*(2*K.card+1) := by
  classical
  let B (e : ι×ι) := angles e.1-angles e.2
  let P := layers ×ˢ layers
  have cover : (layers.biUnion angles)-(layers.biUnion angles) ⊆ P.biUnion B := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
    obtain ⟨i,hi,ai⟩ := mem_biUnion.mp ha
    obtain ⟨j,hj,bj⟩ := mem_biUnion.mp hb
    exact mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,mem_sub.mpr ⟨a,ai,b,bj,rfl⟩⟩
  calc
    _ ≤ (P.biUnion B).card := card_le_card cover
    _ ≤ ∑ e ∈ P, (B e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ P, (2*K.card+1) := by
      apply sum_le_sum
      rintro ⟨i,j⟩ em
      obtain ⟨hi,hj⟩ := mem_product.mp em
      exact one_block _ _ (pos i hi) (pos j hj) (spectrum i hi j hj)
    _ = _ := by simp [P,pow_two]

end Erdos132.AngularDifferenceBudget
#print axioms Erdos132.AngularDifferenceBudget.chord_equal
#print axioms Erdos132.AngularDifferenceBudget.one_block
#print axioms Erdos132.AngularDifferenceBudget.union_difference
