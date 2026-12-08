import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

noncomputable def disagreementWeight {G:Type*} [Fintype G] [DecidableEq G] (u v:G→ℝ) : ℝ :=
  ∑ i,∑ j,u i*v j*(if i=j then 0 else 1)

/-- Two independent marks can disagree only if at least one disagrees
with a third mark. The reference distribution need not be uniform. -/
theorem disagreement_via_reference {G:Type*} [Fintype G] [DecidableEq G]
    (u v w:G→ℝ) (hu:∀ i,0≤u i) (hv:∀ i,0≤v i) (hw:∀ i,0≤w i) :
    disagreementWeight u v*(∑ i,w i)≤
      disagreementWeight u w*(∑ i,v i)+(∑ i,u i)*disagreementWeight v w := by
  classical
  let h (i j:G):ℝ:=if i=j then 0 else 1
  have tri (i j k:G):h i j≤h i k+h j k := by
    dsimp [h]
    split_ifs <;> simp_all
  calc
    _ = ∑ i,∑ j,∑ k,(u i*v j*w k)*h i j := by
      unfold disagreementWeight
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [h]
      ring
    _ ≤ ∑ i,∑ j,∑ k,(u i*v j*w k)*(h i k+h j k) := by
      exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>Finset.sum_le_sum
        (fun k _=>mul_le_mul_of_nonneg_left (tri i j k) (mul_nonneg (mul_nonneg (hu i) (hv j)) (hw k)))))
    _ = (∑ i,∑ j,∑ k,(u i*v j*w k)*h i k)+(∑ i,∑ j,∑ k,(u i*v j*w k)*h j k) := by
      simp only [mul_add,Finset.sum_add_distrib]
    _ = _ := by
      congr 1
      · have swap (i:G) : (∑ j,∑ k,(u i*v j*w k)*h i k)=
            ∑ k,∑ j,(u i*v j*w k)*h i k := Finset.sum_comm
        simp only [swap]
        unfold disagreementWeight
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [h]
        ring
      · unfold disagreementWeight
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [h]
        ring

/-- The two endpoint-preserving transports are dominated by the original
weights at both ends of the translated edge. -/
theorem min_transport_both_ends (a b c d:ℝ)
    (ha:0≤a) (hb:0≤b) (hc:0≤c) (hd:0≤d) :
    min a b*min c d≤a*c ∧ min a b*min c d≤b*d := by
  constructor
  · exact mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hc hd) ha
  · exact mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min hc hd) hb

/-- Replacing one center-restricted mass by its original version incurs
linear error, uniformly in the displacement and physical center. -/
theorem center_mass_defect {L R e:ℝ} (hL:0≤L) (order:L≤R)
    (gap:R-L≤e) : R^2-L^2≤2*e*R := by
  have rpos:0≤R:=hL.trans order
  calc
    R^2-L^2=(R-L)*(R+L) := by ring
    _ ≤ e*(2*R) := mul_le_mul gap (by linarith) (by linarith) ((sub_nonneg.mpr order).trans gap)
    _=2*e*R:=by ring

end E138Regularity.Higher
