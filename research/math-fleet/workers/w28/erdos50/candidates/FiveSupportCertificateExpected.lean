import Mathlib

open scoped BigOperators

namespace W28FiveExpected

def sieve (p : ℕ) : Bool := decide (
  p ≠ 3 ∧ p ≠ 5 ∧
  (p = 3 ∨ p % 3 ≠ 0) ∧ (p = 5 ∨ p % 5 ≠ 0) ∧
  (p = 7 ∨ p % 7 ≠ 0) ∧ (p = 11 ∨ p % 11 ≠ 0) ∧
  (p = 13 ∨ p % 13 ≠ 0) ∧ (p = 17 ∨ p % 17 ≠ 0) ∧
  (p = 19 ∨ p % 19 ≠ 0))

def candidates (r : ℕ) : List ℕ :=
  ((List.range 9).flatMap fun i =>
    (List.range 5).flatMap fun e =>
      (List.range (if r = 1 then 1 else 4)).map fun f =>
        1 + 2 ^ (i + 1) * 5 ^ e * r ^ f).filter sieve

def boxProduct (r : ℕ) : ℚ :=
  let ps := candidates r
  ((((ps.map (fun p => p - 1)).prod : ℕ) : ℚ) / ((ps.prod : ℕ) : ℚ))

def segment (x : ℚ) (u n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, x^(u+i)

def envelope (x : ℚ) (u : ℕ) : ℚ := x^u/(1-x)

def strip (z : ℚ) (a e f A E F : ℕ) : ℚ :=
  segment (1/2) a A * segment (1/5) e E * segment z f F

def stripBudget (z : ℚ) (a e f : ℕ) : ℚ :=
  envelope (1/2) a * envelope (1/5) e * envelope z f

def exterior (z : ℚ) : ℚ :=
  stripBudget z 10 0 0 + stripBudget z 1 5 0 + stripBudget z 1 0 4

def tail (r : ℕ) : ℚ := exterior (if r = 1 then 0 else 1/(r:ℚ))

def reciprocal (r : ℕ) : ℚ :=
  ((candidates r).map (fun p => (1:ℚ)/(p:ℚ))).sum + tail r

def lower (r : ℕ) : ℚ := boxProduct r * (1 - tail r)

def ratioBound (r : ℕ) : ℚ :=
  if 19 ≤ r then lower 1 * (1 - 5/72) else lower r

def third (r : ℕ) : Prop :=
  r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ 19 ≤ r

def proposition : Prop :=
  (∀ (p : ℕ), p.Prime → p ≠ 3 → p ≠ 5 → sieve p = true) ∧
    (∀ (x : ℚ) (u n : ℕ), 0 ≤ x → x < 1 →
      (∑ i ∈ Finset.range n, x^(u+i)) ≤ x^u/(1-x)) ∧
    (∀ (z : ℚ) (A E F : ℕ), 0 ≤ z → z < 1 →
      strip z 10 0 0 A E F + strip z 1 5 0 A E F + strip z 1 0 4 A E F ≤ exterior z) ∧
    (reciprocal 1 < (201:ℚ)/1000) ∧
    ((813:ℚ)/1000 < lower 1) ∧
    (∀ (r : ℕ), 19 ≤ r → (5:ℚ)/(4*((r:ℚ)-1)) ≤ 5/72) ∧
    (∀ (r A E F : ℕ), 19 ≤ r → strip (1/(r:ℚ)) 1 0 1 A E F ≤ 5/72) ∧
    (∀ (r : ℕ), third r → (271:ℚ)/360 < ratioBound r) ∧
    (∀ (r m N v : ℕ), (r = 1 ∨ third r) → N = 4*v → N = 3*m+1 →
      (if r = 1 then 40 ≤ N else 280 ≤ N) →
      ratioBound r * (m:ℚ) ≤ (v:ℚ) → False)

end W28FiveExpected

def W28Expected : Prop := W28FiveExpected.proposition
