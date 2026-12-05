prelude
import Init.Omega
import Init.Data.Nat.Lemmas

namespace A093811.ThreeDigitEnvelope

def digitP : Nat → Nat → Nat
  | 0, _ => 1
  | t+1, n => if n=0 then 1 else n%10 * digitP t (n/10)

def sumAt (y : Nat) : Nat → Nat
  | 0 => 0
  | q+1 => sumAt y q + digitP 3 (y/(q+1))

def localCap (first : Nat) : Nat → Nat
  | 0 => digitP 3 first
  | count+1 => max (localCap first count) (digitP 3 (first+count+1))

theorem localCap_sound {x first count : Nat} (lo : first≤x) (hi : x≤first+count) :
    digitP 3 x ≤ localCap first count := by
  induction count with
  | zero =>
    obtain rfl : x=first := by omega
    exact Nat.le_refl _
  | succ count ih =>
    by_cases z : x=first+count+1
    · rw [z,localCap]
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

def intervalSum (lo hi : Nat) : Nat → Nat
  | 0 => 0
  | q+1 => intervalSum lo hi q + localCap (lo/(q+1)) (hi/(q+1)-lo/(q+1))

theorem intervalSum_sound {lo y hi : Nat} (hl : lo≤y) (hu : y≤hi) (q : Nat) :
    sumAt y q ≤ intervalSum lo hi q := by
  induction q with
  | zero => exact Nat.le_refl _
  | succ q ih =>
    apply Nat.add_le_add ih
    apply localCap_sound (Nat.div_le_div_right hl)
    have low := Nat.div_le_div_right (c:=q+1) hl
    have high := Nat.div_le_div_right (c:=q+1) hu
    omega


def chunk (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => chunk f start k + f (start+k+1)

theorem extend_interval (a b s k : Nat) :
    intervalSum a b (s+k) = intervalSum a b s +
      chunk (fun q => localCap (a/q) (b/q-a/q)) s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change intervalSum a b (s+k) + _ = intervalSum a b s + (chunk _ s k + _)
    rw [ih,Nat.add_assoc]
    rfl

theorem extend_sum (y s k : Nat) :
    sumAt y (s+k) = sumAt y s + chunk (fun q => digitP 3 (y/q)) s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change sumAt y (s+k) + _ = sumAt y s + (chunk _ s k + _)
    rw [ih,Nat.add_assoc]
    rfl
end A093811.ThreeDigitEnvelope
