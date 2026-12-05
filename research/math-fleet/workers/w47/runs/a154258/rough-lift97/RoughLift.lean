module

public import ExactGap
public import Mathlib.Tactic

public section

namespace A154258.RoughLift

/-- A Fibonacci-linear shift dominated by a Fibonacci square belongs to
the closed square band. -/
theorem square_band {s t : ℕ} (ht : 2 ≤ t) (hs : s ≤ 2*t-2) :
    Nat.fib t ^ 2 ≤ Nat.fib s + Nat.fib t ^ 2 ∧
    Nat.fib s + Nat.fib t ^ 2 ≤ 2*Nat.fib t ^ 2 := by
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, t = a+2 := ⟨t-2, by omega⟩
  have h := (A154258.Gap.square_brackets a).1
  have hm := Nat.fib_mono (show s ≤ 2*a+2 by omega)
  omega

/-- Distinct admissible square bands are disjoint, even at consecutive
square indices. -/
theorem next_square_band (a : ℕ) :
    2*Nat.fib (a+2)^2 < Nat.fib (a+3)^2 := by
  have hrec := @Nat.fib_add_two a
  have hrec' := @Nat.fib_add_two (a+1)
  have hm := @Nat.fib_le_fib_succ a
  simp only [show a+1+2=a+3 by omega, show a+1+1=a+2 by omega] at hrec'
  have h : 3*Nat.fib (a+2) ≤ 2*Nat.fib (a+3) := by omega
  have hp := Nat.pow_le_pow_left h 2
  rw [mul_pow,mul_pow] at hp
  norm_num at hp
  have hf := Nat.fib_mono (show 2 ≤ a+2 by omega)
  have hz : Nat.fib 2 = 1 := by decide
  rw [hz] at hf
  have hpos : 0 < Nat.fib (a+2)^2 := by positivity
  omega

theorem square_band_order {s t u v : ℕ} (ht : 2 ≤ t) (hs : s ≤ 2*t-2)
    (htv : t < v) :
    Nat.fib s + Nat.fib t ^ 2 < Nat.fib u + Nat.fib v ^ 2 := by
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, t = a+2 := ⟨t-2, by omega⟩
  have hb := (square_band (s := s) (t := a+2) (by omega) hs).2
  have hn := next_square_band a
  have hm := Nat.pow_le_pow_left (Nat.fib_mono (show a+3 ≤ v by omega)) 2
  omega

/-- Arbitrarily many lifts preserve the given period, with no restriction
on the input or on the multiplier. -/
theorem repeat_mod {M L : ℕ} (h : ∀ i, Nat.fib (i+L)%M = Nat.fib i%M)
    (s k : ℕ) : Nat.fib (s+L*k)%M = Nat.fib s%M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

end A154258.RoughLift

#print axioms A154258.RoughLift.square_band
#print axioms A154258.RoughLift.next_square_band
#print axioms A154258.RoughLift.square_band_order
#print axioms A154258.RoughLift.repeat_mod
