import QueueAntidiagonalBounds
import QueueHoldingAngle
import QueueTerminalMass

noncomputable section
namespace WastlundQueueAntidiagonalStages

open WastlundQueueHoldingProducts WastlundQueueHoldingWedge

theorem minimum_formula (m n k i : ℕ) :
    minimumScale m n k i =
      ((m : ℝ)*n)/((k : ℝ)*((n-k+i : ℕ) : ℝ)*((m-i+1 : ℕ) : ℝ)) := by
  unfold minimumScale mark base rowScale
  push_cast
  simp only [zero_add,add_zero]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem factors_unit {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n) (i : ℕ) (hi : i ≤ k) :
    ∀ a ∈ factors m n k i, 0 ≤ a ∧ a ≤ 1 := by
  induction i with
  | zero => simp [factors]
  | succ i ih =>
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact actual_mark hm hn hi (show 0 < i+1 by omega)
    · exact ih (by omega) a h

theorem residual_mass {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n) :
    ((residualTerminal m n k).map Atom.weight).sum = 1 := by
  have hp (xs : List ℝ) : product 0 xs = 1 := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [product,holding,ih]
  have hf := terminal_factor hk hm hn 0 (by simp)
  rw [hp,one_mul,eval_zero,eval_zero,WastlundQueuePhysicalProducts.weights hk hm hn] at hf
  exact_mod_cast hf.symm

private theorem safe {u : ℂ} (ht : 1-u ≠ 0) (hw : |(1-u).arg| < Real.pi)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) : 1-(a : ℂ)*u ≠ 0 := by
  have h := angle_nonzero (L := 1) ht (by simpa using hw) ([⟨1,[a]⟩] : List Atom)
    (by simp [admissible,ha,ha']) (by simp)
  intro e
  simpa [eval,product,holding,e] using h

private theorem product_ne (u : ℂ) (xs : List ℝ)
    (hs : ∀ a ∈ xs, 1-(a : ℂ)*u ≠ 0) : product u xs ≠ 0 := by
  induction xs with
  | nil => simp [product]
  | cons a xs ih =>
    rw [product]
    exact mul_ne_zero (inv_ne_zero (hs a (by simp)))
      (ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)))

/-- Universal sharp residual-length wedge for the actual rational continuation. -/
theorem continuation {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n) {u : ℂ}
    (ht : 1-u ≠ 0) (hw : ((2*k-3 : ℕ) : ℝ)*|(1-u).arg| < Real.pi) :
    eval u (terminal m n k) ≠ 0 := by
  have hk' : 0 < k := by omega
  have hL : (1 : ℝ) ≤ ((2*k-3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2*k-3 by omega)
  have ha := lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg ((1-u).arg)) hL) hw
  have hs := safe ht ha
  rw [terminal_factor hk' hm hn u hs]
  refine mul_ne_zero (product_ne u _ ?_) (angle_nonzero ht hw _ (terminal_control hk' hm hn) ?_)
  · intro a h
    exact hs a (factors_unit hm hn k le_rfl a h).1 (factors_unit hm hn k le_rfl a h).2
  · rw [residual_mass hk' hm hn]
    norm_num

end WastlundQueueAntidiagonalStages
