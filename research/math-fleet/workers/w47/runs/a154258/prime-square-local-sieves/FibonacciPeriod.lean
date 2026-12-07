module
prelude
public import PrefixFibonacci
import Init.ByCases
import Init.RCases
@[expose] public section
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace SunA154258.PrimeSquareSieve.FibonacciPeriod
open SunA154258.HardRectangle SunA154258.QuartetCore SunA154258.ConsecutiveShifts.PrefixFibonacci

theorem state_repeats (M L : Nat) (left : fastFib L%M=fastFib 0%M)
    (right : fastFib (L+1)%M=fastFib 1%M) (s : Nat) :
    fastFib (s+L)%M=fastFib s%M ∧ fastFib (s+1+L)%M=fastFib (s+1)%M := by
  induction s with
  | zero =>
    exact ⟨by simpa only [Nat.zero_add] using left,by simpa only [Nat.add_comm 1 L] using right⟩
  | succ s ih =>
    refine ⟨ih.2,?_⟩
    calc
      fastFib (s+1+1+L)%M = fastFib ((s+L)+2)%M := by rw [show s+1+1+L=s+L+2 by omega]
      _ = (fastFib (s+L)%M + fastFib (s+L+1)%M)%M := by rw [fstep,Nat.add_mod]
      _ = (fastFib s%M + fastFib (s+1)%M)%M := by
        rw [ih.1,show s+L+1=s+1+L by omega,ih.2]
      _ = (fastFib s+fastFib (s+1))%M := (Nat.add_mod _ _ _).symm
      _ = fastFib (s+1+1)%M := by rw [fstep s]

theorem additive_return {M L : Nat}
    (left : fastFib L%M=fastFib 0%M) (right : fastFib (L+1)%M=fastFib 1%M) (s : Nat) :
    ∃ u, fastFib (s+L)=fastFib s+M*u := by
  have e := (state_repeats M L left right s).1
  have q := Nat.mod_add_div (fastFib (s+L)) M
  have p := Nat.mod_add_div (fastFib s) M
  have qt : fastFib s/M≤fastFib (s+L)/M := Nat.div_le_div_right (fib_mono s (s+L) (by omega))
  have mt := Nat.mul_le_mul_left M qt
  refine ⟨fastFib (s+L)/M-fastFib s/M,?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

-- Check the complete Fibonacci-pair return at index 5040 by kernel normalization.
theorem nineteen_left : fastFib 5040 % 9699690=fastFib 0 % 9699690 := by decide +kernel
theorem nineteen_right : fastFib 5041 % 9699690=fastFib 1 % 9699690 := by decide +kernel
theorem nineteen_period (s : Nat) : ∃ u,fastFib (s+5040)=fastFib s+9699690*u :=
  additive_return nineteen_left nineteen_right s

#print axioms state_repeats
#print axioms nineteen_period
end SunA154258.PrimeSquareSieve.FibonacciPeriod
