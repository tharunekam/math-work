module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Lemmas
public import Init.Omega
public import Init.ByCases

@[expose] public section
namespace Erdos41.ExtensionChartDigits

theorem power_superadd (a b h : Nat) :
    a^(h+1)+b^(h+1) ≤ (a+b)^(h+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have step := Nat.mul_le_mul_right (a+b) ih
    simp only [Nat.add_mul, Nat.mul_add] at step
    simp only [Nat.pow_succ (a+b) (h+1), Nat.pow_succ a (h+1), Nat.pow_succ b (h+1), Nat.mul_add]
    omega

/-- Digits are least-significant first; the same coefficient vector
is interpreted using either the prime radix or the guard radix. -/
def pack (b : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => x + b*pack b xs

theorem change_radix {p B h : Nat} (size : B≤p^(h+1)) (word : List Nat) :
    pack B word ≤ (pack p word)^(h+1) := by
  induction word with
  | nil => simp [pack]
  | cons x xs ih =>
    have scale := Nat.mul_le_mul size ih
    have pow := power_superadd x (p*pack p xs) h
    have xpow := Nat.le_self_pow (show h+1≠0 by omega) x
    rw [Nat.mul_pow] at pow
    simp only [pack]
    omega

/-- Two numbers in a length-one-tail-scale interval can occupy only
two neighboring high integer values when the low part is shorter than the scale. -/
theorem neighbor_high {H x y u v r s : Nat} (_hH : 0<H)
    (hx : x=u*H+r) (hy : y=v*H+s) (hr : r<H) (hs : s<H)
    (order : x≤y) (near : y≤x+H) : u≤v ∧ v≤u+1 := by
  constructor
  · by_cases good : u≤v
    · exact good
    have ineq := Nat.mul_le_mul_right H (show v+1≤u by omega)
    simp only [Nat.add_mul, Nat.one_mul] at ineq
    omega
  · by_cases good : v≤u+1
    · exact good
    have ineq := Nat.mul_le_mul_right H (show u+2≤v by omega)
    simp only [Nat.add_mul, Nat.two_mul] at ineq
    omega

end Erdos41.ExtensionChartDigits
