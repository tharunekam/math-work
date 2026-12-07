import Assignment53

open Finset AdditiveCombinatorics

namespace Erdos28.Sparse53

set_option maxRecDepth 10000

theorem block_value (x : ℕ → ℤ) (start count : ℕ) (f : ℕ → Form) :
    Form.value x (block start count f) =
      ∑ i ∈ Finset.range count, Form.value x (f (start+i)) := by
  induction count with
  | zero => simp [block,Form.value]
  | succ n ih =>
      have e : block start (n+1) f = block start n f ++ f (start+n) := by
        simp [block,List.range_succ,List.flatMap_append]
      rw [e,Form.value_append,ih,Finset.sum_range_succ]

theorem range_zero (n : ℕ) : Finset.range (n+1) = Finset.Iic n := by
  ext a
  simp only [Finset.mem_range,Finset.mem_Iic]
  omega

theorem range_shift (start count : ℕ) (f : ℕ → ℤ) :
    (∑ k ∈ Finset.range count, f (start+k)) = ∑ i ∈ Finset.Ico start (start+count), f i := by
  apply Finset.sum_bij (fun k _ => start+k)
  · intro k hk
    have h := Finset.mem_range.mp hk
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · intro a _ b _ he
    omega
  · intro i hi
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
    exact ⟨i-start,Finset.mem_range.mpr (by omega),by omega⟩
  · intro _ _
    rfl

theorem range_one (n : ℕ) (f : ℕ → ℤ) :
    (∑ k ∈ Finset.range n, f (1+k)) = ∑ h ∈ Finset.Icc 1 n, f h := by
  rw [range_shift]
  have e : Finset.Ico 1 (1+n) = Finset.Icc 1 n := by
    ext h
    simp only [Finset.mem_Ico,Finset.mem_Icc]
    omega
  rw [e]

theorem members_value (T : Finset ℕ) (h : Hyp T) (f : ℕ → ℤ) :
    Form.value (actual T) (members f) = ∑ a ∈ T, f a := by
  rw [members,block_value]
  simp only [Nat.zero_add,Form.value,add_zero,range_zero 328]
  calc
    _ = ∑ a ∈ Finset.Iic 328, f a * PairMask.bit T a := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [read_member _ _ (Finset.mem_Iic.mp ha)]
    _ = _ := DifferenceRows.membership_sum T 328 h.contained f

theorem differences_value (T : Finset ℕ) (f : ℕ → ℤ) :
    Form.value (actual T) (differences f) =
      ∑ h ∈ Finset.Icc 1 328, f h*(FinsetCollision.differenceRep T (h : ℤ) : ℤ) := by
  rw [differences,block_value]
  simp only [Form.value,add_zero]
  rw [range_one 328 (fun h => f h * actual T (Coord.diff h).code)]
  apply Finset.sum_congr rfl
  intro h hh
  rw [read_diff _ _ (Finset.mem_Icc.mp hh).2]

theorem site_value (T : Finset ℕ) (h : Hyp T) (s : ℕ) (hs : s≤656) (f : ℕ → ℤ) :
    Form.value (actual T) (siteForm s f) = f (sumRep (T : Set ℕ) s) := by
  rw [siteForm,block_value]
  simp only [Nat.zero_add]
  have mem := SiteRows.count_mem T h.contained h.zero_mem h.one_mem h.cover h.cap s hs
  rw [← SiteRows.select T s mem f,SiteRows.slots,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j≤7 := by have := Finset.mem_range.mp hj; omega
  simp only [admissible,decide_eq_true_eq]
  split_ifs <;> simp only [Form.value,add_zero,read_site T s j hs hj']

theorem sumForm_value (T : Finset ℕ) (h : Hyp T) (f : ℕ → ℤ) :
    Form.value (actual T) (sumForm f) =
      ∑ s ∈ Finset.Iic 656, f s*(sumRep (T : Set ℕ) s : ℤ) := by
  rw [sumForm,block_value]
  simp only [Nat.zero_add,range_zero 656]
  apply Finset.sum_congr rfl
  intro s hs
  rw [site_value T h s (Finset.mem_Iic.mp hs)]
  exact mul_comm _ _

theorem objective_value (T : Finset ℕ) (h : Hyp T) :
    Form.value (actual T) objective = -2809 := by
  rw [objective,Form.value_append,block_value,block_value]
  simp only [Nat.zero_add,range_zero 656,Form.value,add_zero]
  rw [range_one 328 (fun h => 2 * actual T (Coord.square h).code)]
  have hc : (∑ s ∈ Finset.Iic 656,
      Form.value (actual T) (siteForm s (fun j => -(j : ℤ)^2))) =
      -(∑ s ∈ Finset.Iic 656, (sumRep (T : Set ℕ) s : ℤ)^2) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    exact site_value T h s (Finset.mem_Iic.mp hs) _
  have hd : (∑ j ∈ Finset.Icc (1 : ℕ) 328, 2 * actual T (Coord.square j).code) =
      2*(∑ j ∈ Finset.Icc (1 : ℕ) 328, (FinsetCollision.differenceRep T (j : ℤ) : ℤ)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [read_square T j (Finset.mem_Icc.mp hj).2]
  rw [hc,hd]
  have eqn := FinsetCollision.sumRep_positive_difference T 328 h.contained
  rw [h.card] at eqn
  have lifted : (∑ s ∈ Finset.Iic 656, (sumRep (T : Set ℕ) s : ℤ)^2) =
      2809+2*(∑ j ∈ Finset.Icc (1 : ℕ) 328, (FinsetCollision.differenceRep T (j : ℤ) : ℤ)^2) := by
    exact_mod_cast eqn
  linarith

end Erdos28.Sparse53
