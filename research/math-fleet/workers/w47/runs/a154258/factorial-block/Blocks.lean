module

prelude
public import Init.Data.Nat.Dvd
public import Init.Omega
import Init.RCases

@[expose] public section
namespace A154258.Block

def product : Nat → Nat
  | 0 => 1
  | n+1 => product n * (n+1)

theorem product_pos (n : Nat) : 0 < product n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)

theorem dvd_product {d n : Nat} (hd : 0 < d) (hn : d ≤ n) : d ∣ product n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases Nat.lt_or_ge n d with
    | inl h =>
      have he : d=n+1 := by omega
      subst d
      exact Nat.dvd_mul_left (n+1) (product n)
    | inr h => exact Nat.dvd_trans (ih h) (Nat.dvd_mul_right ..)

/-- Arbitrarily far out, every residual from any shift in [2,C] is composite
at every input in a block of H+1 consecutive integers. -/
theorem run_of_composite_residuals (C H B : Nat) :
    ∃ N : Nat, B < N-H ∧ ∀ j : Nat, j ≤ H → ∀ c : Nat, 2 ≤ c → c ≤ C →
      ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ a*b = N-j-c := by
  let L := C+H+2
  let scale := B+3*L+1
  let N := scale * product L
  have hs : scale ≤ N := by
    have ht := Nat.mul_le_mul_left scale (show 1 ≤ product L from product_pos _)
    simpa only [Nat.mul_one] using ht
  refine ⟨N,by dsimp [scale,L] at hs; omega,?_⟩
  intro j hj c hc hC
  let d := j+c
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hdL : d ≤ L := by dsimp [d,L]; omega
  have hlarge : 2*d < N := by dsimp [scale] at hs; omega
  have hdiv : d ∣ N := Nat.dvd_trans (dvd_product (by omega) hdL) (Nat.dvd_mul_left ..)
  have hsub : d ∣ N-d := Nat.dvd_sub hdiv (Nat.dvd_refl d)
  obtain ⟨b,hb⟩ := hsub
  refine ⟨d,b,hd,?_,?_⟩
  · cases Nat.lt_or_ge b 2 with
    | inr h => exact h
    | inl h =>
      rcases (show b=0 ∨ b=1 by omega) with h0 | h1
      · rw [h0, Nat.mul_zero] at hb; omega
      · rw [h1, Nat.mul_one] at hb; omega
  · dsimp [d] at hb ⊢
    omega

end A154258.Block

#print axioms A154258.Block.run_of_composite_residuals
