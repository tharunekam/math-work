import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FleetHelpers.SmallBlockMass
open Finset
variable {I : Type*}

noncomputable def f (s : ℝ) : ℝ := s * (1/3-s) * (2/3-s)

theorem join (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s : a+b ≤ 2/3) : f (a+b) ≤ f a + f b := by
  have id : f a + f b - f (a+b) = a*b*(2-3*(a+b)) := by unfold f; ring
  have nn := mul_nonneg (mul_nonneg ha hb) (by linarith only [s] : 0 ≤ 2-3*(a+b))
  linarith only [id,nn]

theorem carry (a b : ℝ) (ha : a ≤ 1/3) (hb : b ≤ 1/3) :
    f (a+b-1/3) ≤ f a + f b := by
  have id : f a + f b - f (a+b-1/3) = (1/3-a)*(1/3-b)*(2-3*(a+b)) := by
    unfold f; ring
  have nn := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
    (by linarith only [ha,hb] : 0 ≤ 2-3*(a+b))
  linarith only [id,nn]

/-- Fill complete thirds one at a time. The cost f of the remaining
mass never exceeds the sum of the costs of the individual blocks. -/
theorem pack (x : I → ℝ) (s : Finset I) :
    (∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1/3) →
    ∃ (k : ℕ) (r : ℝ), 0 ≤ r ∧ r < 1/3 ∧
      (∑ i ∈ s, x i) = (k : ℝ)/3 + r ∧ f r ≤ ∑ i ∈ s, f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨0,0,by norm_num,by norm_num,?_,?_⟩ <;> simp [f]
  | insert a s ha ih =>
    intro h
    obtain ⟨aa,ab⟩ := h a (mem_insert_self a s)
    obtain ⟨k,r,rn,rc,hr,hf⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    by_cases fit : x a + r < 1/3
    · refine ⟨k,x a + r,add_nonneg aa rn,fit,?_,?_⟩
      · rw [sum_insert ha,hr]
        ring
      · rw [sum_insert ha]
        exact (join _ _ aa rn (by linarith only [fit])).trans (add_le_add_right hf _)
    · have lower : 1/3 ≤ x a+r := le_of_not_gt fit
      refine ⟨k+1,x a+r-1/3,sub_nonneg.mpr lower,by linarith only [rc,ab],?_,?_⟩
      · rw [sum_insert ha,hr]
        push_cast
        ring
      · rw [sum_insert ha]
        exact (carry _ _ ab rc.le).trans (add_le_add_right hf _)

/-- A single block in the open interval (1/3,2/3) cannot make the
aggregate block term negative when all its complementary blocks are small. -/
theorem one_large (x : I → ℝ) (s : Finset I) (a : ℝ)
    (ha : 1/3 < a) (hb : a < 2/3)
    (small : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1/3)
    (mass : a + (∑ i ∈ s, x i) = 1) :
    0 ≤ f a + ∑ i ∈ s, f (x i) := by
  obtain ⟨k,r,hn,hs,hm,hf⟩ := pack x s small
  have lt : (k : ℝ) < 2 := by linarith only [ha,mass,hm,hn]
  have hi : k < 2 := by exact_mod_cast lt
  have nz : k ≠ 0 := by
    intro z
    rw [z] at hm
    norm_num at hm
    linarith only [hm,hs,mass,hb]
  have eq : k = 1 := by omega
  rw [eq] at hm
  norm_num at hm
  have rr : r = 2/3-a := by linarith only [hm,mass]
  have cancel : f a + f (2/3-a) = 0 := by unfold f; ring
  rw [rr] at hf
  linarith only [cancel,hf]

/-- All small blocks may be merged if their total mass is below one third. -/
theorem small_total (x : I → ℝ) (s : Finset I)
    (small : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1/3)
    (mass : (∑ i ∈ s, x i) < 1/3) :
    f (∑ i ∈ s, x i) ≤ ∑ i ∈ s, f (x i) := by
  obtain ⟨k,r,hn,_,hm,hf⟩ := pack x s small
  have lt : (k : ℝ) < 1 := by linarith only [mass,hm,hn]
  have hi : k < 1 := by exact_mod_cast lt
  have z : k = 0 := by omega
  rw [hm,z]
  simpa using hf
end FleetHelpers.SmallBlockMass
