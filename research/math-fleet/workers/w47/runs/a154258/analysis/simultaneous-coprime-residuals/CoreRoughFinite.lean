module

prelude
public import CoreSmallTrial
public import CoreRough53
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

abbrev HasRough53 (n B : Nat) :=
  ∃ h, AllowedIn n B h ∧ 53 ≤ leastDivisor (n-h)

abbrev RoughStamp (n B : Nat) (s : CandidateStamp) :=
  2 ≤ s.2.1 ∧ 2 ≤ s.2.2 ∧ (fib s.2.1%2=1 ∨ fib s.2.2%2=1) ∧
    fib s.2.1+fib s.2.2^2=s.1 ∧ s.1 ≤ B ∧ 53 ≤ n-s.1 ∧ (n-s.1)%2=1 ∧
    SmallTrial (n-s.1) (n-s.1)

theorem rough_of_stamp {n B : Nat} (small : n < 35*35) (s : CandidateStamp)
    (facts : RoughStamp n B s) :
    ∃ h, AllowedIn n B h ∧ 53 ≤ leastDivisor (n-h) ∧ HasOnlyTrivialDivisors (n-h) := by
  obtain ⟨si,ti,par,eq,b,sz,od,trial⟩ := facts
  have lp := smallTrial_identifies (show 1<n-s.1 by omega) (show n-s.1<35*35 by omega) trial
  have prime := leastDivisor_prime (show 1<n-s.1 by omega)
  rw [lp] at prime
  exact ⟨s.1,⟨⟨_,_,si,ti,par,eq⟩,b,by omega,od⟩,by omega,prime⟩

private theorem fib_step (n : Nat) : fib n ≤ fib (n+1) := by
  cases n with
  | zero => decide
  | succ n =>
    change (fibPair n).2 ≤ (fibPair n).1+(fibPair n).2
    omega

private theorem fib_mono {a b : Nat} (h : a ≤ b) : fib a ≤ fib b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (fib_step _)

theorem no_rough_at_54 (B : Nat) : ¬HasRough53 54 B := by
  rintro ⟨h,⟨⟨s,t,hs,ht,_,eq⟩,_,sz,_⟩,rough⟩
  have s1 := fib_mono hs
  have t1 := fib_mono ht
  change 1 ≤ fib s at s1
  change 1 ≤ fib t at t1
  have sq := Nat.mul_le_mul t1 t1
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at eq
  have upper := (leastDivisor_spec (show 1<54-h by omega)).2 (54-h) (by omega) (Nat.dvd_refl _)
  omega

#print axioms no_rough_at_54
#print axioms rough_of_stamp
end A154258.ResidueCertificate.Core
