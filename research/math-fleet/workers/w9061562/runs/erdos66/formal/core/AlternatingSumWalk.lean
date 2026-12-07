import Std

namespace Erdos66.AlternatingSumWalk

/-- Successive reflections in two target sums translate their even vertices. -/
theorem evenVertex (p q : Int) (v : Nat → Int) (k : Nat)
    (edges : ∀ j < k, v (2*j) + v (2*j+1) = p ∧
      v (2*j+1) + v (2*j+2) = q) :
    v (2*k) = v 0 + (k : Int) * (q-p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun j hj => edges j (by omega))
    obtain ⟨hfirst, hsecond⟩ := edges k (by omega)
    rw [show 2 * (k + 1) = 2*k+2 by omega]
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- The union of the off-diagonal matchings for distinct integer sums
cannot contain an alternating cycle of positive even length. -/
theorem noClosedWalk (p q : Int) (hne : p ≠ q) (v : Nat → Int) (k : Nat)
    (hk : 0 < k) (edges : ∀ j < k, v (2*j) + v (2*j+1) = p ∧
      v (2*j+1) + v (2*j+2) = q) : v (2*k) ≠ v 0 := by
  intro closed
  have drift := evenVertex p q v k edges
  have prod : (k : Int) * (q-p) = 0 := by omega
  rcases Int.mul_eq_zero.mp prod with hk0 | hqp <;> omega

end Erdos66.AlternatingSumWalk

#print axioms Erdos66.AlternatingSumWalk.evenVertex
#print axioms Erdos66.AlternatingSumWalk.noClosedWalk
