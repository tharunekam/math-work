import Std

namespace W163.SimplexThreshold

def triangle (a b c : Bool) : Bool := (a ^^ b) ^^ c

def norm (g u v : Bool) : Bool := triangle g u v

-- The cone normalization recovers exactly the edge with the appropriate cut.
theorem normal_iff (g u v t : Bool) :
    norm g u v = t ↔ g = triangle t u v := by
  cases g <;> cases u <;> cases v <;> cases t <;> decide

-- Diagonal grid potential alpha(i,j) xor u(i+j).
theorem diagonal_edge (a b c u v : Bool) :
    triangle (a ^^ u) (b ^^ v) c = triangle (triangle a b c) u v := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> decide

theorem diagonal_center (a u : Bool) :
    triangle false (a ^^ u) a = u := by
  cases a <;> cases u <;> decide

-- An old tetrahedron is equivalent to the anchored triangle condition.
theorem anchored_old (t a b c : Bool) :
    (t ^^ triangle a b c) = false ↔ t = triangle a b c := by
  cases t <;> cases a <;> cases b <;> cases c <;> decide

-- Root membership gives an equivalence relation if the abstract roots add
-- as r(i,j)+r(j,k)=r(i,k), and W is closed under this sum.
theorem root_transitive {I V : Type} (root : I → I → V)
    (add : V → V → V) (W : V → Prop)
    (hadd : ∀ i j k, add (root i j) (root j k) = root i k)
    (hclosed : ∀ x y, W x → W y → W (add x y))
    (i j k : I) (hij : W (root i j)) (hjk : W (root j k)) :
    W (root i k) := by
  rw [← hadd i j k]
  exact hclosed _ _ hij hjk

theorem root_symmetric {I V : Type} (root : I → I → V)
    (W : V → Prop) (hs : ∀ i j, root i j = root j i)
    (i j : I) (h : W (root i j)) : W (root j i) := by
  rw [← hs i j]
  exact h

-- Add the per-block linear budgets without using a maximum overlap rank.
theorem budget_sum (x y h c p q : Nat)
    (hx : p ≤ c*x) (hy : q ≤ c*y) (hh : x+y ≤ h) :
    p+q ≤ c*h := by
  calc
    p+q ≤ c*x+c*y := Nat.add_le_add hx hy
    _ = c*(x+y) := (Nat.mul_add c x y).symm
    _ ≤ c*h := Nat.mul_le_mul_left c hh

#print axioms normal_iff
#print axioms diagonal_edge
#print axioms diagonal_center
#print axioms anchored_old
#print axioms root_transitive
#print axioms root_symmetric
#print axioms budget_sum

end W163.SimplexThreshold
