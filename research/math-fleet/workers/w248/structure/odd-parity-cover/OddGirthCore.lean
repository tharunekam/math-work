import Init

namespace MO515077.OddGirth

/-- The nonzero centralizer of the reduction of [[10,3],[3,1]] modulo
two has no singular matrix. Entries are enumerated in row-major order. -/
theorem invertible_centralizer : ∀ a b c d : Bool,
    b = c → (a.xor b) = d → d = (a.xor c) → (c.xor d) = (b.xor d) →
    (a || b || c || d) = true → ((a && d).xor (b && c)) = true := by decide

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int

/-- Exact integral conjugation by B with the inverse on the left. -/
def shift (x : Mat) : Mat :=
  ⟨10*x.a + 3*x.b - 30*x.c - 9*x.d,
   3*x.a + x.b - 9*x.c - 3*x.d,
   -30*x.a - 9*x.b + 100*x.c + 30*x.d,
   -9*x.a - 3*x.b + 30*x.c + 10*x.d⟩

def delta (x : Mat) : Mat :=
  ⟨(shift x).a-x.a,(shift x).b-x.b,(shift x).c-x.c,(shift x).d-x.d⟩

theorem integral_recurrence (x : Mat) :
    (delta (shift (shift x))).a + (delta x).a = 119*(delta (shift x)).a ∧
    (delta (shift (shift x))).b + (delta x).b = 119*(delta (shift x)).b ∧
    (delta (shift (shift x))).c + (delta x).c = 119*(delta (shift x)).c ∧
    (delta (shift (shift x))).d + (delta x).d = 119*(delta (shift x)).d := by
  simp only [delta,shift]
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem abs_choice (x y z : Int) (h : 119*y = x+z) :
    59*y.natAbs ≤ max x.natAbs z.natAbs := by
  have l := Int.natAbs_add_le x z
  rw [←h,Int.natAbs_mul] at l
  change 119*y.natAbs ≤ x.natAbs+z.natAbs at l
  have hx := Nat.le_max_left x.natAbs z.natAbs
  have hz := Nat.le_max_right x.natAbs z.natAbs
  omega

/-- A nonzero middle entry in an integral recurrence forces exponential
growth somewhere in an interval. The interval has length 2k+1. -/
theorem middle_growth (a : Nat → Nat)
    (bend : ∀ i, 59*a (i+1) ≤ max (a i) (a (i+2))) (k i : Nat) :
    ∃ j, i ≤ j ∧ j ≤ i+2*k ∧ 59^k*a (i+k) ≤ a j := by
  induction k generalizing i with
  | zero => exact ⟨i,by omega,by omega,by simp⟩
  | succ k ih =>
    have edge := bend (i+k)
    have power : 59^(k+1)*a (i+(k+1)) = 59^k*(59*a (i+k+1)) := by
      simp only [Nat.pow_succ,Nat.mul_assoc,Nat.add_assoc]
    by_cases left : a (i+k+2) ≤ a (i+k)
    · rw [Nat.max_eq_left left] at edge
      obtain ⟨j,lo,hi,large⟩ := ih i
      refine ⟨j,lo,by omega,?_⟩
      rw [power]
      exact Nat.le_trans (Nat.mul_le_mul_left _ edge) large
    · rw [Nat.max_eq_right (by omega : a (i+k) ≤ a (i+k+2))] at edge
      obtain ⟨j,lo,hi,large⟩ := ih (i+2)
      have index : (i+2)+k = i+k+2 := by omega
      rw [index] at large
      refine ⟨j,by omega,by omega,?_⟩
      rw [power]
      exact Nat.le_trans (Nat.mul_le_mul_left _ edge) large

theorem middle_bound (x : Nat → Int)
    (rec : ∀ i, 119*x (i+1) = x i + x (i+2)) (k i bound : Nat)
    (bounded : ∀ j, i ≤ j → j ≤ i+2*k → (x j).natAbs ≤ bound) :
    59^k*(x (i+k)).natAbs ≤ bound := by
  obtain ⟨j,lo,hi,large⟩ := middle_growth (fun t => (x t).natAbs)
    (fun t => abs_choice _ _ _ (rec t)) k i
  exact Nat.le_trans large (bounded j lo hi)

#print axioms invertible_centralizer
#print axioms integral_recurrence
#print axioms middle_bound

end MO515077.OddGirth
