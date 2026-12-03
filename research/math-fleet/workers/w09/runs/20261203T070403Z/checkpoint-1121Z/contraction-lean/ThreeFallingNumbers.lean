import ThreeNumbers

namespace MO121687.ThreeFalling
open ThreeCertificate (degree weight)

/-- Evaluate a polynomial of degree at most four in falling-factorial basis. -/
def fallFour (x : ℕ) (a : ℕ → ℕ) : ℕ :=
  a 0+x*(a 1+(x-1)*(a 2+(x-2)*(a 3+(x-3)*a 4)))

def fastLeft (n D k j : ℕ) : ℕ :=
  2^n * D * (degree n).descFactorial 8 * (n-2)^k * (n-1)^j

def fastRight (n : ℕ) (w : Array ℕ) (k j : ℕ) : ℕ :=
  let r := degree n
  n^(k+j) * fallFour (r-k-j) (fun i =>
    fallFour (r-k-i) (fun b => weight w i b * (r-i-b).descFactorial (8-i-b)))

def checkRow (n D : ℕ) (w : Array ℕ) (k : ℕ) : Bool :=
  (List.range (degree n-k+1)).all (fun j => decide (fastRight n w k j ≤ fastLeft n D k j))

def check (n D : ℕ) (w : Array ℕ) : Bool :=
  (List.range (degree n+1)).all (checkRow n D w)

theorem check_of_rows {n D : ℕ} {w : Array ℕ}
    (h : ∀ k ≤ degree n, checkRow n D w k = true) : check n D w = true := by
  apply List.all_eq_true.mpr
  intro k hk
  exact h k (by have := List.mem_range.mp hk; omega)

end MO121687.ThreeFalling
