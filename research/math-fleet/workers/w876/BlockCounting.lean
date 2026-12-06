import CyclicRotation

/-!
# Counting the rotated blocks in the Sidon construction

`count P x` counts marks at indices strictly less than x.  A complete
period can be cut so its translated finite block meets the mean at every
prefix, including both endpoints.
-/

namespace SidonCounting

def count (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => count P n + (P n).toNat

theorem count_mono (P : Nat → Bool) {x y : Nat} (h : x ≤ y) :
    count P x ≤ count P y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    simp only [count]
    omega

theorem count_subset {P Q : Nat → Bool} (h : ∀ n, P n = true → Q n = true) (n : Nat) :
    count P n ≤ count Q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [count]
    have hbit : (P n).toNat ≤ (Q n).toNat := by
      cases hp : P n with
      | false => exact Nat.zero_le _
      | true => simp [h n hp, Bool.toNat]
    omega

def block (R : Nat → Bool) (start period cut n : Nat) : Bool :=
  if start ≤ n ∧ n < start + period then R (cut + (n - start)) else false

private theorem before_block (R : Nat → Bool) (start period cut n : Nat) (hn : n ≤ start) :
    count (block R start period cut) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : ¬ start ≤ n := by omega
    simp [count, block, hlt, ih (by omega)]

theorem count_block_prefix (R : Nat → Bool) (start period cut k : Nat) (hk : k ≤ period) :
    count R (cut + k) = count R cut + count (block R start period cut) (start + k) := by
  induction k with
  | zero => simp [before_block]
  | succ k ih =>
    have hlow : start ≤ start + k := by omega
    have hhigh : start + k < start + period := by omega
    have heq := ih (by omega)
    have hb : block R start period cut (start + k) = R (cut + k) := by
      unfold block
      rw [if_pos ⟨hlow, hhigh⟩, Nat.add_sub_cancel_left]
    change count R (cut + k) + (R (cut + k)).toNat =
      count R cut + (count (block R start period cut) (start + k) +
        (block R start period cut (start + k)).toNat)
    rw [hb, heq, Nat.add_assoc]

theorem count_period_gain (R : Nat → Bool) (v : Nat) (per : ∀ i, R (i + v) = R i)
    (n : Nat) : count R (n + v) = count R n + count R v := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [count, per, ih]
    omega

theorem exists_block_at_mean (R : Nat → Bool) (start v : Nat) (hv : 0 < v)
    (per : ∀ i, R (i + v) = R i) :
    ∃ t < v, ∀ k ≤ v, count R v * k ≤ v * count (block R start v t) (start + k) := by
  obtain ⟨t, ht, h⟩ := SidonRotation.prefix_at_least_mean
    (fun n => ((count R n : Nat) : Int)) hv ((count R v : Nat) : Int)
    (fun n => by rw [count_period_gain R v per n, Int.natCast_add])
  refine ⟨t, ht, fun k hk => ?_⟩
  have hb := h k hk
  rw [count_block_prefix R start v t k hk, Int.natCast_add] at hb
  have hc : ((count R t : Nat) : Int) + ↑(count (block R start v t) (start + k)) -
      ↑(count R t) = ↑(count (block R start v t) (start + k)) := by omega
  rw [hc] at hb
  exact Int.ofNat_le.mp (by simpa only [Int.natCast_mul] using hb)

end SidonCounting
