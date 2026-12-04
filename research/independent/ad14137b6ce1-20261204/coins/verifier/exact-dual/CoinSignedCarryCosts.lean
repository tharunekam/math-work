import Mathlib

namespace CoinSignedDual

def bitInt (b : Bool) : ℤ := if b then 1 else 0

def Step (b c e : Bool) : Prop :=
  if b then bitInt c ≤ bitInt e else bitInt e ≤ bitInt c

def Valid (n : ℕ) (b c : ℕ → Bool) : Prop :=
  ∀ i < n, Step (b i) (c i) (c (i + 1))

def digit (b c e : Bool) : ℤ := bitInt b + bitInt c - 2 * bitInt e

def posDigit (b c e : Bool) : ℤ := if digit b c e = 1 then 1 else 0
def negDigit (b c e : Bool) : ℤ := if digit b c e = -1 then 1 else 0

theorem step_costs {b c e : Bool} (h : Step b c e) :
    posDigit b c e + bitInt e + (if b then bitInt c else 0) = bitInt b + bitInt c ∧
    negDigit b c e + bitInt c = (if b then 0 else bitInt c) + bitInt e ∧
    digit b c e = posDigit b c e - negDigit b c e := by
  cases b <;> cases c <;> cases e <;>
    norm_num [Step, bitInt, posDigit, negDigit, digit] at *

def posCost (n : ℕ) (b c : ℕ → Bool) : ℤ :=
  (∑ i ∈ Finset.range n, posDigit (b i) (c i) (c (i+1))) + bitInt (c n)

def negCost (n : ℕ) (b c : ℕ → Bool) : ℤ :=
  ∑ i ∈ Finset.range n, negDigit (b i) (c i) (c (i+1))

def ones (n : ℕ) (b : ℕ → Bool) : ℤ := ∑ i ∈ Finset.range n, bitInt (b i)

theorem carry_costs {n : ℕ} {b c : ℕ → Bool} (h : Valid n b c) :
    posCost n b c + (∑ i ∈ Finset.range n, if b i then bitInt (c i) else 0) =
      ones n b + bitInt (c 0) ∧
    negCost n b c + bitInt (c 0) =
      (∑ i ∈ Finset.range n, if b i then 0 else bitInt (c i)) + bitInt (c n) := by
  induction n with
  | zero => simp [posCost, negCost, ones]
  | succ n ih =>
    obtain ⟨hp, hn⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨hps, hns, _⟩ := step_costs (h n (by omega))
    simp only [posCost, negCost, ones, Finset.sum_range_succ] at hp hn ⊢
    omega

theorem carry_value (n : ℕ) (b c : ℕ → Bool) :
    (∑ i ∈ Finset.range n, (2:ℤ)^i * digit (b i) (c i) (c (i+1))) +
      2^n * bitInt (c n) =
    (∑ i ∈ Finset.range n, (2:ℤ)^i * bitInt (b i)) + bitInt (c 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, pow_succ, digit] at ih ⊢
    linear_combination ih

theorem step_lattice {b p q r s : Bool} (hu : Step b p q) (hv : Step b r s) :
    Step b (p && r) (q && s) ∧ Step b (p || r) (q || s) := by
  cases b <;> cases p <;> cases q <;> cases r <;> cases s <;>
    norm_num [Step, bitInt] at *

theorem valid_lattice {n : ℕ} {b u v : ℕ → Bool} (hu : Valid n b u) (hv : Valid n b v) :
    Valid n b (fun i => u i && v i) ∧ Valid n b (fun i => u i || v i) :=
  ⟨fun i hi => (step_lattice (hu i hi) (hv i hi)).1,
   fun i hi => (step_lattice (hu i hi) (hv i hi)).2⟩

end CoinSignedDual

#print axioms CoinSignedDual.step_costs
#print axioms CoinSignedDual.carry_costs
#print axioms CoinSignedDual.carry_value
#print axioms CoinSignedDual.valid_lattice
