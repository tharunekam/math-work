prelude
import RamseyPaleyMaskArithmetic
import RamseyPaleyTightHandle

namespace Erdos77PaleyStrictListGap

open Erdos77PaleyMaskArithmetic Erdos77PaleyBase Erdos77PaleyCompression Erdos77PaleyTight

private abbrev D : Nat := 577812147698766807757681
private abbrev U : Nat := 2447651535877124874612727

private theorem rounded {n s : Nat} (h : n*D^s≤U^s) : n*1000000^s ≤ 4236068^s := by
  apply Nat.le_of_mul_le_mul_right (c:=D^s) _ (Nat.pow_pos (by decide))
  calc
    _ = (n*D^s)*1000000^s := by ac_rfl
    _ ≤ U^s*1000000^s := Nat.mul_le_mul_right _ h
    _ = (U*1000000)^s := (Nat.mul_pow ..).symm
    _ ≤ (4236068*D)^s := Nat.pow_le_pow_left (by decide) _
    _ = _ := Nat.mul_pow ..

set_option exponentiation.threshold 2000 in
set_option maxRecDepth 64000 in
private theorem growth (s : Nat) (hs : 1384≤s) : 5*4236068^s < 4241000^s := by
  have base : 5*4236068^1384 < 4241000^1384 := by decide +kernel
  have h (k : Nat) : 5*4236068^(1384+k) < 4241000^(1384+k) := by
    induction k with
    | zero => exact base
    | succ k ih =>
      rw [Nat.add_succ,Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (by decide))
        (Nat.mul_le_mul_left _ (by decide))
  simpa only [Nat.add_sub_of_le hs] using h (s-1384)

/-- Quantitative list advantage, in exact integers and uniform in word length,
for every ordinary code on the twelve outsiders. -/
theorem exponential_advantage (s n : Nat) (W : Nat → Nat → Nat)
    (valid : ∀ a, a<n → ∀ j, j<s → W a j∈outside)
    (separate : ∀ a, a<n → ∀ b, b<n → a≠b → ∃ j, j<s ∧ hit (W a j) (W b j)=false) :
    n*4241000^s ≤ 5*(mass pay s 0)*4236068^s := by
  have hi := optimal_code_upper s n W valid separate
  have hu : n*D^s≤U^s := by
    apply Int.ofNat_le.mp
    exact hi
  have lower : 4241000^s ≤ 5*(mass pay s 0)*1000000^s := calc
    _ = 4241^s*1000^s := Nat.mul_pow 4241 1000 s
    _ ≤ (5*mass pay s 0*1000^s)*1000^s := Nat.mul_le_mul_right _ (rate s)
    _ = _ := by rw [show (1000000:Nat)=1000*1000 by decide,Nat.mul_pow]; ac_rfl
  apply Nat.le_of_mul_le_mul_right (c:=1000000^s) _ (Nat.pow_pos (by decide))
  calc
    _ = 4241000^s*(n*1000000^s) := by ac_rfl
    _ ≤ (5*mass pay s 0*1000000^s)*4236068^s := Nat.mul_le_mul lower (rounded hu)
    _ = _ := by ac_rfl

/-- At every length at least 1384 the ternary-mask four-list construction's
message count is strictly greater than the size of any ordinary separated
code on the twelve actual outsiders. -/
theorem ordinary_smaller (s n : Nat) (hs : 1384≤s) (W : Nat → Nat → Nat)
    (valid : ∀ a, a<n → ∀ j, j<s → W a j∈outside)
    (separate : ∀ a, a<n → ∀ b, b<n → a≠b → ∃ j, j<s ∧ hit (W a j) (W b j)=false) :
    n<mass pay s 0 := by
  have hi := optimal_code_upper s n W valid separate
  have hu : n*D^s≤U^s := by
    apply Int.ofNat_le.mp
    exact hi
  have lower : 4241000^s ≤ 5*(mass pay s 0)*1000000^s := calc
    _ = 4241^s*1000^s := Nat.mul_pow 4241 1000 s
    _ ≤ (5*mass pay s 0*1000^s)*1000^s := Nat.mul_le_mul_right _ (rate s)
    _ = _ := by rw [show (1000000:Nat)=1000*1000 by decide,Nat.mul_pow]; ac_rfl
  by_cases smaller : n<mass pay s 0
  · exact smaller
  · have bigger : mass pay s 0≤n := by omega
    have contradiction : 4241000^s ≤ 5*4236068^s := calc
      _ ≤ _ := lower
      _ ≤ (5*n)*1000000^s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bigger)
      _ = 5*(n*1000000^s) := Nat.mul_assoc ..
      _ ≤ _ := Nat.mul_le_mul_left _ (rounded hu)
    exact False.elim (Nat.not_le_of_gt (growth s hs) contradiction)

end Erdos77PaleyStrictListGap

#print axioms Erdos77PaleyStrictListGap.exponential_advantage
#print axioms Erdos77PaleyStrictListGap.ordinary_smaller
