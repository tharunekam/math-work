import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

def fourDigitValue : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 4 * fourDigitValue n (fun i => f (i+1))

def fourDigitMass : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + fourDigitMass n (fun i => f (i+1))

def fourDigitHistogram : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a::l, i => (if i=a then 1 else 0) + fourDigitHistogram l i

theorem four_digit_add (n : ℕ) (f g : ℕ → ℕ) :
    fourDigitValue n (fun i => f i + g i) = fourDigitValue n f + fourDigitValue n g ∧
    fourDigitMass n (fun i => f i + g i) = fourDigitMass n f + fourDigitMass n g := by
  induction n generalizing f g with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hv,hm⟩ := ih (fun i => f (i+1)) (fun i => g (i+1))
    simp only [fourDigitValue, fourDigitMass]
    constructor
    · rw [hv]
      omega
    · rw [hm]
      omega

theorem four_digit_zero (n : ℕ) :
    fourDigitValue n (fun _ => 0) = 0 ∧ fourDigitMass n (fun _ => 0) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp only [fourDigitValue, fourDigitMass, ih.1, ih.2, Nat.mul_zero, Nat.zero_add, and_self]

theorem four_digit_unit {n a : ℕ} (ha : a < n) :
    fourDigitValue n (fun i => if i=a then 1 else 0) = 4^a ∧
    fourDigitMass n (fun i => if i=a then 1 else 0) = 1 := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    cases a with
    | zero =>
      simp only [fourDigitValue, fourDigitMass, if_true, Nat.succ_ne_zero, if_false,
        (four_digit_zero n).1, (four_digit_zero n).2, Nat.mul_zero, Nat.add_zero, pow_zero, and_self]
    | succ a =>
      obtain ⟨hv,hm⟩ := ih (by omega : a < n)
      simp only [fourDigitValue, fourDigitMass, Nat.zero_ne_add_one, if_false,
        Nat.add_right_cancel_iff, Nat.zero_add, hv, hm, pow_succ]
      exact ⟨Nat.mul_comm _ _, trivial⟩

theorem four_digit_histogram_value {n : ℕ} (l : List ℕ) (hb : ∀ a ∈ l, a < n) :
    fourDigitValue n (fourDigitHistogram l) = (l.map (fun a => 4^a)).sum ∧
    fourDigitMass n (fourDigitHistogram l) = l.length := by
  induction l with
  | nil => exact four_digit_zero n
  | cons a l ih =>
    obtain ⟨hi,hm⟩ := ih (fun b h => hb b (List.mem_cons_of_mem a h))
    obtain ⟨hu,hw⟩ := four_digit_unit (hb a List.mem_cons_self)
    obtain ⟨hc,hs⟩ := four_digit_add n (fun i => if i=a then 1 else 0) (fourDigitHistogram l)
    constructor
    · calc
        _ = fourDigitValue n (fun i => if i=a then 1 else 0) + fourDigitValue n (fourDigitHistogram l) := hc
        _ = 4^a + (l.map (fun j => 4^j)).sum := congrArg₂ Nat.add hu hi
        _ = _ := rfl
    · calc
        _ = fourDigitMass n (fun i => if i=a then 1 else 0) + fourDigitMass n (fourDigitHistogram l) := hs
        _ = 1 + l.length := congrArg₂ Nat.add hw hm
        _ = _ := Nat.add_comm _ _

theorem four_digit_bound (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 4) :
    fourDigitValue n f < 4^n ∧
    (fourDigitValue n f + 1 = 4^n → fourDigitMass n f = 3*n) := by
  induction n generalizing f with
  | zero => exact ⟨by change 0 < 1; decide, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨hb,hm⟩ := ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    have h0 := hf 0 (by omega)
    rw [fourDigitValue, fourDigitMass, pow_succ]
    constructor
    · omega
    · intro he
      have hd : fourDigitValue n (fun i => f (i+1)) + 1 = 4^n := by omega
      have hsum := hm hd
      omega

theorem four_digit_unique (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i < n, f i < 4)
    (hg : ∀ i < n, g i < 4) (he : fourDigitValue n f = fourDigitValue n g) :
    ∀ i < n, f i=g i := by
  induction n generalizing f g with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [fourDigitValue, fourDigitValue] at he
    have hf0 := hf 0 (by omega)
    have hg0 := hg 0 (by omega)
    have h0 : f 0 = g 0 := by omega
    have ht : fourDigitValue n (fun i => f (i+1)) = fourDigitValue n (fun i => g (i+1)) := by omega
    intro i hi
    cases i with
    | zero => exact h0
    | succ i =>
      exact ih (fun j => f (j+1)) (fun j => g (j+1)) (fun j hj => hf (j+1) (by omega))
        (fun j hj => hg (j+1) (by omega)) ht i (by omega)

theorem four_power_multiset_rigidity {m : ℕ} (xs ys : List ℕ)
    (hx : ∀ i ∈ xs, i < m) (hy : ∀ i ∈ ys, i < m)
    (hxc : ∀ i < m, fourDigitHistogram xs i < 4) (hyc : ∀ i < m, fourDigitHistogram ys i < 4)
    (hxl : xs.length < 3*m) (hyl : ys.length < 3*m)
    (he : Nat.ModEq (4^m-1) (xs.map (fun i => 4^i)).sum (ys.map (fun i => 4^i)).sum) :
    ∀ i < m, fourDigitHistogram xs i = fourDigitHistogram ys i := by
  obtain ⟨hxv,hxm⟩ := four_digit_histogram_value xs hx
  obtain ⟨hyv,hym⟩ := four_digit_histogram_value ys hy
  obtain ⟨hxb,hxe⟩ := four_digit_bound m _ hxc
  obtain ⟨hyb,hye⟩ := four_digit_bound m _ hyc
  have hxn : fourDigitValue m (fourDigitHistogram xs) + 1 ≠ 4^m := by
    intro h
    have hh := hxe h
    omega
  have hyn : fourDigitValue m (fourDigitHistogram ys) + 1 ≠ 4^m := by
    intro h
    have hh := hye h
    omega
  have hh := he.eq_of_lt_of_lt (by omega) (by omega)
  exact four_digit_unique m _ _ hxc hyc (hxv.trans (hh.trans hyv.symm))

end MathFleet.W23.A401119
