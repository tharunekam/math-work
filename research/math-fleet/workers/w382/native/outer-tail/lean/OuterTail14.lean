import Extrema

namespace FourTermInterval.OuterTwenty
open FourTermInterval.Extrema
set_option maxRecDepth 131072
set_option maxHeartbeats 0

def fourteen : List Nat := [6003255,6003259,7033703,7220461,7452855,7461431,
  7562603,7576119,7744743,7744749,7744967,7769799]

private theorem count_le_length (s : Nat → Bool) (a n : Nat) : count s a n ≤ n := by
  induction n generalizing a with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have h := ih (a+1)
    cases bit : s a <;> simp [count,bit] <;> omega

theorem split_count (s : Nat → Bool) (a n m : Nat) :
    count s a (n+m) = count s a n + count s (a+n) m := by
  induction n generalizing a with
  | zero => simp [count]
  | succ k ih =>
    have finish : a+1+k = a+(k+1) := by omega
    cases bit : s a <;> simp [Nat.succ_add,count,bit,ih,finish,Nat.add_assoc] <;> omega

theorem count_equal {s t : Nat → Bool} (a n : Nat)
    (same : ∀ i, a ≤ i → i < a+n → s i = t i) : count s a n = count t a n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    have h := same a (by omega) (by omega)
    have tail := ih (a+1) (fun i lo hi => same i (by omega) (by omega))
    simp only [count,h,tail]

theorem count_sub {s t : Nat → Bool} (a n : Nat)
    (sub : ∀ i, a ≤ i → i < a+n → s i = true → t i = true) :
    count s a n ≤ count t a n := by
  induction n generalizing a with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have tail := ih (a+1) (fun i lo hi chosen => sub i (by omega) (by omega) chosen)
    have h := sub a (by omega) (by omega)
    cases x : s a <;> cases y : t a <;> simp [count,x,y] at h ⊢ <;> omega

theorem same_masks {s t : Nat → Bool} (a n : Nat)
    (sub : ∀ i, a ≤ i → i < a+n → s i = true → t i = true)
    (eq : count s a n = count t a n) : mask s a n = mask t a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have rest (i : Nat) (lo : a+1 ≤ i) (hi : i < a+1+n) (on : s i = true) : t i = true :=
      sub i (by omega) (by omega) on
    have bound := count_sub (s := s) (t := t) (a+1) n rest
    cases x : s a <;> cases y : t a
    · simp [count,x,y] at eq
      simp [mask,x,y,ih (a+1) rest eq]
    · simp [count,x,y] at eq
      omega
    · have yes := sub a (Nat.le_refl _) (by omega) x
      simp [y] at yes
    · simp [count,x,y] at eq
      simp [mask,x,y,ih (a+1) rest eq]

private theorem table_covers : classify id fourteen 23 0 [] 0 14 = true := by decide +kernel
private theorem table_counts : fourteen.all (fun w => decide (count w.testBit 0 23 = 14)) = true := by decide +kernel

theorem fourteen_weight {w : Nat} (member : w ∈ fourteen) : count w.testBit 0 23 = 14 :=
  of_decide_eq_true (List.all_eq_true.mp table_counts w member)

theorem fourteen_covers {t : Nat → Bool} (free : Free t 23) (big : 14 ≤ count t 0 23) :
    mask t 0 23 ∈ fourteen := by
  have h := classify_sound (caps := id) free (fun a n _ => count_le_length t a n)
    23 0 [] 0 14 (by decide) (by simp) big table_covers
  simpa only [Nat.pow_zero,Nat.one_mul,Nat.zero_add] using h

#print axioms fourteen_covers
#print axioms fourteen_weight
end FourTermInterval.OuterTwenty
