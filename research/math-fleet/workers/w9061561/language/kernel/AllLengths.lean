prelude
import Init.Data.Int.Lemmas
import Init.Omega
import PackedTransitions
import PackedLayers0
import PackedLayers4
import PackedLayers8
import PackedLayers12
import PackedLayers16
import PackedLayers20
import PackedLayers24
import PackedRecurrence
import PackedGrowth

namespace W9061561.Packed

set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

private theorem all_at (n : Nat) (f : Nat → Bool) (h : all n f = true)
    (i : Nat) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' := Bool.and_eq_true_iff.mp h
    by_cases e : i = n
    · simpa [e] using h'.2
    · exact ih h'.1 (by omega)

private theorem total_congr (n : Nat) {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem total_add (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

private theorem mul_total (n : Nat) (a : Int) (f : Nat → Int) :
    a * total n f = total n (fun i => a * f i) := by
  induction n with
  | zero => exact Int.mul_zero _
  | succ n ih => simp only [total, Int.mul_add, ih]

private theorem total_zero (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; rfl

private theorem total_swap (a b : Nat) (f : Nat → Nat → Int) :
    total a (fun i => total b (f i)) = total b (fun j => total a (fun i => f i j)) := by
  induction a with
  | zero => exact (total_zero b).symm
  | succ a ih => simp only [total, ih, total_add]

private theorem edges_bounded_test :
    all 32 (fun s => all 10 (fun d => decide (next s d < 32))) = true := by decide +kernel

private theorem bounded_next (s d : Nat) (hs : s < 32) (hd : d < 10) : next s d < 32 :=
  of_decide_eq_true (all_at 10 _ (all_at 32 _ edges_bounded_test s hs) d hd)

private theorem step_congr {f g : Nat → Int} (h : ∀ t, t < 32 → f t = g t)
    (s : Nat) (hs : s < 32) : step f s = step g s :=
  total_congr 10 (fun d hd => h _ (bounded_next s d hs hd))

/-- Enumerate digit words by repeated transfer from the accepting states. -/
def suffixCount : Nat → Nat → Int
  | 0, s => if s == 0 || s == 4 then 0 else 1
  | n+1, s => step (suffixCount n) s

private theorem certified_layers : all 28 verifiedLayer = true := by
  simp only [all, layer_0, layer_1, layer_2, layer_3, layer_4, layer_5, layer_6, layer_7, layer_8, layer_9, layer_10, layer_11, layer_12, layer_13, layer_14, layer_15, layer_16, layer_17, layer_18, layer_19, layer_20, layer_21, layer_22, layer_23, layer_24, layer_25, layer_26, layer_27, Bool.true_and]

private theorem sample_correct (k : Nat) (hk : k ≤ 28) (s : Nat) (hs : s < 32) :
    sample k s = suffixCount k s := by
  induction k generalizing s with
  | zero => exact eq_of_beq (all_at 32 _ initial_certified s hs)
  | succ k ih =>
    have layer := all_at 28 _ certified_layers k (by omega)
    have cell : sample (k+1) s = step (sample k) s := eq_of_beq (all_at 32 _ layer s hs)
    exact cell.trans (step_congr (fun t ht => ih (by omega) t ht) s hs)

private def weighted (n s : Nat) : Int := total 29 (fun i => coeff i * suffixCount (n+i) s)

private theorem weighted_zero (s : Nat) (hs : s < 32) : weighted 0 s = defect s := by
  unfold weighted
  simp only [Nat.zero_add]
  calc
    _ = total 29 (fun i => coeff i * sample i s) := total_congr 29
      (fun i hi => congrArg (fun x => coeff i * x) (sample_correct i (by omega) s hs).symm)
    _ = defect s := eq_of_beq (all_at 32 _ recurrence_residual_certified s hs)

private theorem weighted_succ (n s : Nat) : weighted (n+1) s = step (weighted n) s := by
  unfold weighted step
  have shift (i : Nat) : n+1+i = (n+i)+1 := by omega
  simp only [shift, suffixCount, step, mul_total]
  apply total_swap

private theorem fixed_weight (n s : Nat) (hs : s < 32) : weighted n s = defect s := by
  induction n generalizing s with
  | zero => exact weighted_zero s hs
  | succ n ih =>
    calc
      _ = step (weighted n) s := weighted_succ n s
      _ = step defect s := step_congr ih s hs
      _ = defect s := eq_of_beq (all_at 32 _ stationary_certified.1 s hs)

/-- Every length satisfies the same exact order-28 recurrence starting from the full mask. -/
theorem scalar_recurrence (n : Nat) : total 29 (fun i => coeff i * suffixCount (n+i) 31) = 0 :=
  (fixed_weight n 31 (by decide)).trans stationary_certified.2

#print axioms scalar_recurrence

end W9061561.Packed
