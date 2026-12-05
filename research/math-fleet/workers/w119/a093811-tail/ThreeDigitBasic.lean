prelude
import Init.Omega
import Init.Data.Nat.Lemmas

namespace A093811.ThreeDigitEnvelope

def digitP : Nat → Nat → Nat
  | 0, _ => 1
  | t+1, n => if n=0 then 1 else n%10 * digitP t (n/10)

def cap : Nat → Nat
  | 0 => digitP 3 0
  | n+1 => max (cap n) (digitP 3 (n+1))

theorem digitP_le_cap {a b : Nat} (h : a≤b) : digitP 3 a≤cap b := by
  induction b with
  | zero =>
    obtain rfl : a=0 := by omega
    exact Nat.le_refl _
  | succ b ih =>
    by_cases last : a=b+1
    · rw [last,cap]
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

def envelope : Nat → Nat
  | 0 => 0
  | q+1 => envelope q + cap (999/(q+1))

def sumAt (y : Nat) : Nat → Nat
  | 0 => 0
  | q+1 => sumAt y q + digitP 3 (y/(q+1))

theorem sum_le_envelope {y : Nat} (hy : y≤999) (q : Nat) :
    sumAt y q ≤ envelope q := by
  induction q with
  | zero => exact Nat.le_refl _
  | succ q ih =>
    exact Nat.add_le_add ih (digitP_le_cap (Nat.div_le_div_right hy))

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem exact_envelope : envelope 999=5107 := by decide +kernel

theorem all_mantissas {y : Nat} (hy : y≤999) : sumAt y 999 ≤ 5107 := by
  rw [←exact_envelope]
  exact sum_le_envelope hy _

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem sharp_witness : sumAt 999 99 = 2076 ∧ sumAt 999 999 = 4007 := by decide +kernel

#print axioms digitP_le_cap
#print axioms sum_le_envelope
#print axioms exact_envelope
#print axioms all_mantissas
#print axioms sharp_witness

def checkWindow (q limit first : Nat) : Nat → Bool
  | 0 => true
  | count+1 => checkWindow q limit first count && decide (sumAt (first+count) q ≤ limit)

theorem window_sound {q limit first count y : Nat} (h : checkWindow q limit first count = true)
    (lo : first≤y) (hi : y<first+count) : sumAt y q ≤ limit := by
  induction count with
  | zero => omega
  | succ count ih =>
    obtain ⟨prior,last⟩ := Bool.and_eq_true_iff.mp h
    by_cases z : y=first+count
    · exact z ▸ of_decide_eq_true last
    · exact ih prior (by omega)


end A093811.ThreeDigitEnvelope
