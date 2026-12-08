import Mathlib

namespace Erdos132.TwelveGrid

structure Coeff where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq, Repr

def one : Coeff := ⟨1,0,0,0⟩
def gen : Coeff := ⟨0,1,0,0⟩

def add (x y : Coeff) : Coeff := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def sub (x y : Coeff) : Coeff := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩

/-- Reduced product in the basis 1,s,s²,s³ for s⁴=s²−1. -/
def mul (x y : Coeff) : Coeff :=
  let c₄ := x.b*y.d + x.c*y.c + x.d*y.b
  let c₅ := x.c*y.d + x.d*y.c
  let c₆ := x.d*y.d
  ⟨x.a*y.a-c₄-c₆, x.a*y.b+x.b*y.a-c₅,
    x.a*y.c+x.b*y.b+x.c*y.a+c₄, x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a+c₅⟩

def eval (x : Coeff) (s : ℂ) : ℂ := x.a+x.b*s+x.c*s^2+x.d*s^3

theorem mul_eval (x y : Coeff) (s : ℂ) (hs : s^4-s^2+1=0) :
    eval (mul x y) s = eval x s * eval y s := by
  unfold eval mul
  push_cast
  linear_combination -((x.b*y.d+x.c*y.c+x.d*y.b : ℂ) +
    (x.c*y.d+x.d*y.c : ℂ)*s + (x.d*y.d : ℂ)*(s^2+1))*hs

def power : ℕ → Coeff
  | 0 => one
  | k+1 => mul (power k) gen

theorem power_eval (n : ℕ) (s : ℂ) (hs : s^4-s^2+1=0) : eval (power n) s = s^n := by
  induction n with
  | zero => simp [power,one,eval]
  | succ n ih => rw [power,mul_eval _ _ _ hs,ih,pow_succ]; simp [gen,eval]

/-- A full turn in the cyclotomic basis, indexed modulo twelve. -/
def residue : Fin 12 → Coeff :=
  ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩,
    ⟨0, 0, 0, 1⟩, ⟨-1, 0, 1, 0⟩, ⟨0, -1, 0, 1⟩,
    ⟨-1, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, -1, 0⟩,
    ⟨0, 0, 0, -1⟩, ⟨1, 0, -1, 0⟩, ⟨0, 1, 0, -1⟩]

private theorem residue_step : ∀ i : Fin 12, mul (residue i) gen = residue (i + 1) := by
  decide

theorem power_residue (n : ℕ) : power n = residue (n : Fin 12) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [power, ih, Nat.cast_succ] using residue_step (n : Fin 12)

def difference (k a u : ℕ) : Coeff := sub (add (power u) (power (k*u))) (power (a*u))

def product (k a : ℕ) : Coeff :=
  mul (mul (difference k a 1) (difference k a 5))
      (mul (difference k a 7) (difference k a 11))

set_option maxRecDepth 4096 in
theorem four_norms : product 5 0 = ⟨4,0,0,0⟩ ∧ product 6 2 = ⟨4,0,0,0⟩ ∧
    product 8 0 = ⟨4,0,0,0⟩ ∧ product 9 2 = ⟨4,0,0,0⟩ := by
  simp only [product, difference, power_residue]
  decide

def near (i j : Fin 12) : Bool :=
  let g := i-j
  g == 1 || g == 2 || g == 10 || g == 11

def window (base i : Fin 12) : Bool := i == base || i == base+1 || i == base+2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem three_slots : ∀ i j : Fin 12, near 0 i → near 0 j → near i j →
    ∃ b : Fin 12, window b 0 ∧ window b i ∧ window b j := by decide

set_option maxRecDepth 16000 in
theorem no_four : ∀ i j k : Fin 12, near 0 i → near 0 j → near 0 k →
    near i j → near i k → near j k → False := by decide

#print axioms mul_eval
#print axioms power_eval
#print axioms power_residue
#print axioms four_norms
#print axioms three_slots
#print axioms no_four

end Erdos132.TwelveGrid
