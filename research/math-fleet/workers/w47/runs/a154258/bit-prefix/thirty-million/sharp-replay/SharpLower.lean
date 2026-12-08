module

public import SharpRows00
public import SharpRows02
public import SharpRows04
public import SharpRows06
public import SharpRows08
public import SharpRows10
public import SharpRows12
public import SharpRows14
public import SharpRows16
public import SharpRows18
public import SharpRows20
public import SharpRows22
public import SharpRows24
public import SharpRows26
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.Sharp
open A154258.Bits
theorem proper_divisor (s : Fin 28) (t : Fin 15) : proper s.val t.val := by
  obtain ⟨k,lt⟩ := s
  match k,lt with
  | 0,_ => exact row0 t
  | 1,_ => exact row1 t
  | 2,_ => exact row2 t
  | 3,_ => exact row3 t
  | 4,_ => exact row4 t
  | 5,_ => exact row5 t
  | 6,_ => exact row6 t
  | 7,_ => exact row7 t
  | 8,_ => exact row8 t
  | 9,_ => exact row9 t
  | 10,_ => exact row10 t
  | 11,_ => exact row11 t
  | 12,_ => exact row12 t
  | 13,_ => exact row13 t
  | 14,_ => exact row14 t
  | 15,_ => exact row15 t
  | 16,_ => exact row16 t
  | 17,_ => exact row17 t
  | 18,_ => exact row18 t
  | 19,_ => exact row19 t
  | 20,_ => exact row20 t
  | 21,_ => exact row21 t
  | 22,_ => exact row22 t
  | 23,_ => exact row23 t
  | 24,_ => exact row24 t
  | 25,_ => exact row25 t
  | 26,_ => exact row26 t
  | 27,_ => exact row27 t
  | m+28,h => omega
private theorem next_fib (n : Nat) : f n ≤ f (n+1) := by
  cases n with
  | zero => decide
  | succ n =>
    change (Core.fibPair n).2 ≤ (Core.fibPair n).1+(Core.fibPair n).2
    omega

private theorem fib_mono_core {a b : Nat} (ha : a ≤ b) : f a ≤ f b := by
  induction ha with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (next_fib _)
theorem least_shift_at_17582216 (p s t : Nat) (prime : ∀ a b, a*b=p → a=1 ∨ b=1)
    (hs : 1<s) (ht : 1<t)
    (eq : p+(Core.fibPair s).1+(Core.fibPair t).1^2=17582216) :
    196443 ≤ (Core.fibPair s).1+(Core.fibPair t).1^2 := by
  change p+f s+(f t)^2=17582216 at eq
  change 196443 ≤ f s+(f t)^2
  by_cases small : f s+(f t)^2 < 196443
  · have s28 : s<28 := by
      by_cases big : 28≤s
      · have ge := fib_mono_core big
        rw [show f 28 = 317811 by decide +kernel] at ge
        omega
      · omega
    have t15 : t<15 := by
      by_cases big : 15≤t
      · have ge := Nat.pow_le_pow_left (fib_mono_core big) 2
        rw [show (f 15)^2=372100 by decide +kernel] at ge
        omega
      · omega
    let d := divisors[15*s+t]?.getD 0
    obtain ⟨hd,hp,hm⟩ := proper_divisor ⟨s,s28⟩ ⟨t,t15⟩ hs ht small
    have diff : 17582216-(f s+(f t)^2)=p := by omega
    change 1<d at hd
    change d<17582216-(f s+(f t)^2) at hp
    change (17582216-(f s+(f t)^2))%d=0 at hm
    rw [diff] at hp hm
    obtain ⟨k,factor⟩ := Nat.dvd_of_mod_eq_zero hm
    rcases prime d k factor.symm with one | one
    · omega
    · rw [one,Nat.mul_one] at factor
      omega
  · omega

#print axioms least_shift_at_17582216
end A154258.SegmentedPrimeCover.Sharp
