module

prelude
public import CorePrefix
public import GapTransfer
import Init.RCases
import Init.Data.Nat.Lemmas

@[expose] public section
namespace A154258.Block
open A154258.Bits.Core

abbrev F (n : Nat) : Nat := (fibPair n).1

theorem F_succ_succ (i : Nat) : F (i+2) = F i + F (i+1) := rfl

theorem F_mono_one (i : Nat) : F i ≤ F (i+1) := by
  cases i with
  | zero => decide
  | succ i => rw [F_succ_succ i]; omega

theorem F_pos (i : Nat) : 0 < F (i+1) := by
  induction i with
  | zero => decide
  | succ i ih => have h := F_mono_one (i+1); omega

theorem F_at_least (i : Nat) : i+1 ≤ F (i+2) := by
  induction i with
  | zero => decide
  | succ i ih =>
    change i+2 ≤ F (i+3)
    have h : F (i+3) = F (i+1) + F (i+2) := F_succ_succ (i+1)
    have hp := F_pos i
    omega

theorem odd_neighbors (i : Nat) : F i % 2 = 1 ∨ F (i+1) % 2 = 1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    change F (i+1)%2=1 ∨ F (i+2)%2=1
    rw [F_succ_succ]
    rw [Nat.add_mod]
    omega

private theorem crossed {f : Nat → Nat} {m : Nat} (h0 : f 0 ≤ m) :
    ∀ k, m < f k → ∃ j, f j ≤ m ∧ m < f (j+1) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro h
    cases Nat.lt_or_ge m (f k) with
    | inl h' => exact ih h'
    | inr h' => exact ⟨k,h',h⟩

/-- An odd Fibonacci number of admissible index always lies in (g/6,g/2]. -/
theorem odd_fib_in_window (g : Nat) (hg : 4 ≤ g) :
    ∃ s, 1 < s ∧ F s % 2 = 1 ∧ 2*F s ≤ g ∧ g < 6*F s := by
  let m := g/2
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hstart : F (0+3) ≤ m := by change 2 ≤ m; exact hm
  have hend : m < F (m+3) := by have h : m+2 ≤ F (m+3) := F_at_least (m+1); omega
  obtain ⟨j,hlo,hhi⟩ := crossed (f := fun k => F (k+3)) hstart m hend
  change F (j+3) ≤ m at hlo
  change m < F (j+4) at hhi
  have hrec : F (j+4) = F (j+2) + F (j+3) := F_succ_succ (j+2)
  have hrec' : F (j+3) = F (j+1) + F (j+2) := F_succ_succ (j+1)
  have hmon : F (j+1) ≤ F (j+2) := F_mono_one (j+1)
  have hmon' : F (j+2) ≤ F (j+3) := F_mono_one (j+2)
  cases Decidable.em (F (j+3) % 2 = 1) with
  | inl ho => exact ⟨j+3,by omega,ho,by dsimp [m] at hlo; omega,by dsimp [m] at hhi; omega⟩
  | inr ho =>
    have hod : F (j+2)%2=1 ∨ F (j+3)%2=1 := odd_neighbors (j+2)
    exact ⟨j+2,by omega,by omega,by dsimp [m] at hlo; omega,by dsimp [m] at hhi; omega⟩

/-- One odd Fibonacci term works simultaneously for every square up to half
the gap. Each constructed shift is the least even if all positive shifts are allowed. -/
theorem least_fibonacci_shifts_in_gap {P : Nat → Prop} {p g : Nat}
    (hp : P p) (gap : ∀ z, p < z → z < p+g → ¬ P z) (hg : 4 ≤ g) :
    ∃ s, 1 < s ∧ F s % 2 = 1 ∧ ∀ t, 1 < t → 2*(F t)^2 ≤ g →
      let c := F s + (F t)^2
      g < 6*c ∧ p+c ≤ p+g ∧
      (∃ r, P r ∧ r+c=p+c) ∧ ∀ r d, P r → 0 < d → r+d=p+c → c ≤ d := by
  obtain ⟨s,hs,ho,hsmall,hbig⟩ := odd_fib_in_window g hg
  refine ⟨s,hs,ho,?_⟩
  intro t _ ht
  dsimp only
  have hc : p+(F s+(F t)^2) ≤ p+g := by omega
  refine ⟨by omega,hc,⟨p,hp,rfl⟩,?_⟩
  intro r d hr hd he
  have h := gap_forces_shift gap hc hr hd he
  omega

end A154258.Block
#print axioms A154258.Block.odd_fib_in_window
#print axioms A154258.Block.least_fibonacci_shifts_in_gap
