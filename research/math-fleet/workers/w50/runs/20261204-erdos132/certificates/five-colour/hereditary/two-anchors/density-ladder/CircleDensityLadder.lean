import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos132.CircleDensityLadder

/-- In the small-quotient regime the Kneser lower bound pins the exact
number of quotient cosets. All counts here are natural numbers. -/
theorem critical {m a b h q : ℕ} (hm : 0<m) (period : q=b*m) (capacity : h≤a*m)
    (kneser : 2*(a*m)≤q+m) (small : q<2*h) : b+1=2*a := by
  have low : (2*a)*m≤(b+1)*m := by
    calc
      (2*a)*m=2*(a*m) := Nat.mul_assoc _ _ _
      _≤q+m := kneser
      _=(b+1)*m := by rw [period];ring
  have high : b*m<(2*a)*m := by
    calc
      b*m=q := period.symm
      _<2*h := small
      _≤2*(a*m) := Nat.mul_le_mul_left _ capacity
      _=(2*a)*m := (Nat.mul_assoc _ _ _).symm
  have left : 2*a≤b+1 := by
    by_contra! off
    have := Nat.mul_lt_mul_of_pos_right off hm
    omega
  have right : b<2*a := by
    by_contra! off
    have := Nat.mul_le_mul_right m off
    omega
  omega

/-- The successive physical density cutoffs are 2/3, 3/5, 4/7, and so on. -/
theorem at_most {a b m h n k : ℕ} (odd : b+1=2*a) (order : b*m≤n)
    (capacity : h≤a*m) (density : (k+1)*n<(2*k+1)*h) : a≤k := by
  by_contra! off
  obtain ⟨j,rfl⟩ : ∃j : ℕ,a=j+1 := ⟨a-1,by omega⟩
  have shape : b=2*j+1 := by omega
  have coeff : (2*k+1)*(j+1)≤(k+1)*b := by rw [shape];nlinarith only [off]
  have contradiction : (k+1)*n<(k+1)*n :=
    calc
      (k+1)*n<(2*k+1)*h := density
      _≤(2*k+1)*((j+1)*m) := Nat.mul_le_mul_left _ capacity
      _=((2*k+1)*(j+1))*m := (Nat.mul_assoc _ _ _).symm
      _≤((k+1)*b)*m := Nat.mul_le_mul_right m coeff
      _=(k+1)*(b*m) := Nat.mul_assoc _ _ _
      _≤(k+1)*n := Nat.mul_le_mul_left _ order
  exact (Nat.lt_irrefl _) contradiction

/-- If the final allowed number of angular phases is attained, missing
vertices and excess ambient sites satisfy a single joint budget. -/
theorem defect {k b m h n : ℕ} (odd : b+1=2*k) (order : b*m≤n)
    (capacity : h≤k*m) (density : (k+1)*n<(2*k+1)*h) :
    (k+1)*(n-b*m)+(2*k+1)*(k*m-h)<m := by
  let u:=n-b*m
  let v:=k*m-h
  have nu : n=b*m+u := by dsimp [u];omega
  have hv : h+v=k*m := by dsimp [v];omega
  have right : (k+1)*n+(2*k+1)*v<(2*k+1)*(k*m) := by
    calc
      (k+1)*n+(2*k+1)*v<(2*k+1)*h+(2*k+1)*v := Nat.add_lt_add_right density _
      _=(2*k+1)*(h+v) := (Nat.mul_add _ _ _).symm
      _=(2*k+1)*(k*m) := by rw [hv]
  obtain ⟨j,rfl⟩ : ∃j : ℕ,k=j+1 := ⟨k-1,by omega⟩
  have shape : b=2*j+1 := by omega
  rw [nu,shape] at right
  change ((j+1)+1)*u+(2*(j+1)+1)*v<m
  nlinarith only [right]

end Erdos132.CircleDensityLadder
#print axioms Erdos132.CircleDensityLadder.critical
#print axioms Erdos132.CircleDensityLadder.at_most
#print axioms Erdos132.CircleDensityLadder.defect
