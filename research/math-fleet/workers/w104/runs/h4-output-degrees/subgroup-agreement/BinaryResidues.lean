import Init
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.Grind.Lemmas
import Init.Data.List.Lemmas
import Init.Omega

namespace A401119.BinaryResidues
open Lean.Grind

def xorBits : List Bool → List Bool → List Bool
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a ^^ b) :: xorBits as bs

theorem length_xorBits (a b : List Bool) (h : a.length = b.length) :
    (xorBits a b).length = a.length := by
  induction a generalizing b with
  | nil => simpa [xorBits] using h.symm
  | cons t a ih =>
    cases b with
    | nil => rfl
    | cons u b =>
      simp only [xorBits, List.length_cons] at *
      exact congrArg (· + 1) (ih b (Nat.succ.inj h))

def step (poly : List Bool) : List Bool → List Bool
  | [] => []
  | false :: bs => bs ++ [false]
  | true :: bs => xorBits (bs ++ [false]) poly

def advance (poly start : List Bool) : Nat → List Bool
  | 0 => start
  | n+1 => step poly (advance poly start n)

theorem length_step (c a : List Bool) (h : a.length = c.length) :
    (step c a).length = a.length := by
  cases a with
  | nil => rfl
  | cons t a =>
    cases t with
    | false => simp [step]
    | true =>
      rw [step, length_xorBits]
      · simp
      · simpa using h

theorem length_advance (c a : List Bool) (h : a.length = c.length) (n : Nat) :
    (advance c a n).length = a.length := by
  induction n with
  | zero => rfl
  | succ n ih => exact (length_step c _ (ih.trans h)).trans ih

variable {K : Type} [Field K] [IsCharP K 2]

def eval (x : K) : List Bool → K
  | [] => 0
  | b :: bs => (if b then x^bs.length else 0) + eval x bs

theorem eval_xorBits (x : K) (a b : List Bool) (h : a.length = b.length) :
    eval x (xorBits a b) = eval x a + eval x b := by
  induction a generalizing b with
  | nil => simp [xorBits, eval]; grind
  | cons t a ih =>
    cases b with
    | nil => simp at h
    | cons u b =>
      have hab : a.length = b.length := Nat.succ.inj h
      have e := ih b hab
      have l := length_xorBits a b hab
      cases t <;> cases u <;> simp only [xorBits, eval, Bool.xor, l, hab] at * <;> grind

theorem eval_shift (x : K) (a : List Bool) :
    eval x (a ++ [false]) = x * eval x a := by
  induction a with
  | nil => simp [eval]; grind
  | cons t a ih =>
    cases t <;> simp only [List.cons_append, eval, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add, Semiring.pow_succ] <;> grind

theorem eval_step (x : K) (c a : List Bool) (h : a.length = c.length)
    (hc : x ^ c.length = eval x c) : eval x (step c a) = x*eval x a := by
  cases a with
  | nil => simp [step, eval]; grind
  | cons t a =>
    cases t with
    | false => simp [step, eval, eval_shift]; grind
    | true =>
      have hl : (a ++ [false]).length = c.length := by simpa using h
      have hx : x^(a.length+1) = eval x c := by
        rw [show a.length+1 = c.length from h]
        exact hc
      rw [Semiring.pow_succ] at hx
      rw [step, eval_xorBits x _ _ hl, eval_shift]
      simp [eval]; grind

theorem eval_advance (x : K) (c a : List Bool) (h : a.length = c.length)
    (hc : x ^ c.length = eval x c) (n : Nat) :
    eval x (advance c a n) = eval x a * x^n := by
  induction n with
  | zero => simp [advance, Semiring.pow_zero, Semiring.mul_one]
  | succ n ih =>
    rw [advance, eval_step x c _ ((length_advance c a h n).trans h) hc, ih, Semiring.pow_succ]
    grind

theorem power_eq_one (x : K) (c a : List Bool) (h : a.length = c.length)
    (hc : x ^ c.length = eval x c) (ha : eval x a = 1) (n : Nat)
    (hres : advance c a n = a) : x^n = 1 := by
  have e := eval_advance x c a h hc n
  rw [hres, ha, Semiring.one_mul] at e
  exact e.symm

theorem power_pair_eq (x : K) (c a : List Bool) (h : a.length = c.length)
    (hc : x ^ c.length = eval x c) (ha : eval x a = 1) (i j k l : Nat)
    (hres : xorBits (advance c a i) (advance c a j) =
      xorBits (advance c a k) (advance c a l)) : x^i+x^j=x^k+x^l := by
  have e := congrArg (eval x) hres
  have hi (n : Nat) := length_advance c a h n
  rw [eval_xorBits x _ _ ((hi i).trans (hi j).symm), eval_xorBits x _ _ ((hi k).trans (hi l).symm),
    eval_advance x c a h hc, eval_advance x c a h hc, eval_advance x c a h hc,
    eval_advance x c a h hc, ha] at e
  simpa [Semiring.one_mul] using e

#print axioms power_pair_eq

end A401119.BinaryResidues
