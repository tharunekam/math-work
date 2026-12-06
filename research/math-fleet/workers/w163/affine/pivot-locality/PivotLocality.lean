import Lean

namespace W163.PivotLocality

theorem pathParity (a b c : Bool) :
    (((a ^^ b) ^^ c) ^^ c) = false ↔ a = b := by
  cases a <;> cases b <;> cases c <;> decide

theorem pathCoherence (G : Nat → Nat → Bool) (q r p : Nat)
    (h : (((G q r ^^ G q p) ^^ G r p) ^^ G r p) = false) :
    G q r = G q p :=
  (pathParity _ _ _).mp h

theorem cubeTriangle (a b : Bool) : ((a ^^ b) ^^ b) = a := by
  cases a <;> cases b <;> decide

theorem coboundaryEven (ab ac ad bc bd cd : Bool) :
    (((((ab ^^ ac) ^^ bc) ^^ ((ab ^^ ad) ^^ bd)) ^^
      ((ac ^^ ad) ^^ cd)) ^^ ((bc ^^ bd) ^^ cd)) = false := by
  cases ab <;> cases ac <;> cases ad <;> cases bc <;> cases bd <;> cases cd <;> decide

inductive Trie where
  | leaf
  | fork (l r : Trie)

def leaves : Trie → Nat
  | .leaf => 1
  | .fork l r => leaves l + leaves r

def height : Trie → Nat
  | .leaf => 0
  | .fork l r => Nat.succ (max (height l) (height r))

def capacity : Nat → Nat
  | 0 => 1
  | n+1 => capacity n + capacity n

theorem capacityMono (a b : Nat) (h : a ≤ b) : capacity a ≤ capacity b := by
  induction b generalizing a with
  | zero =>
    have hz : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hb : a ≤ b
    · have hs := ih a hb
      simp only [capacity]
      omega
    · have he : a = b+1 := by omega
      subst a
      exact Nat.le_refl _

theorem treeBound (t : Trie) : leaves t ≤ capacity (height t) := by
  induction t with
  | leaf => decide
  | fork l r hl hr =>
    have hL := capacityMono (height l) (max (height l) (height r))
      (Nat.le_max_left _ _)
    have hR := capacityMono (height r) (max (height l) (height r))
      (Nat.le_max_right _ _)
    simp only [leaves, height, capacity]
    omega

theorem capacityPow (n : Nat) : capacity n = 2^n := by
  induction n with
  | zero => decide
  | succ n ih => simp [capacity, ih, Nat.pow_succ, Nat.mul_two]

theorem treePowerBound (t : Trie) : leaves t ≤ 2^(height t) := by
  rw [← capacityPow]
  exact treeBound t

end W163.PivotLocality

#print axioms W163.PivotLocality.pathParity
#print axioms W163.PivotLocality.pathCoherence
#print axioms W163.PivotLocality.cubeTriangle
#print axioms W163.PivotLocality.coboundaryEven
#print axioms W163.PivotLocality.capacityMono
#print axioms W163.PivotLocality.treeBound
#print axioms W163.PivotLocality.capacityPow
#print axioms W163.PivotLocality.treePowerBound
