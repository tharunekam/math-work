module
prelude
public import Init
public import Init.Grind

@[expose] public section
namespace Erdos41.StretchCounting

def squares (xs : List Nat) := (xs.map (fun x => x^2)).sum

private theorem paired (x y : Nat) : 2*x*y≤x^2+y^2 := by
  have aux (a d : Nat) : 2*a*(a+d)≤a^2+(a+d)^2 := by
    have eq : a^2+(a+d)^2=2*a*(a+d)+d^2 := by grind only
    rw [eq]; exact Nat.le_add_right _ _
  by_cases lt : x≤y
  · obtain ⟨d,rfl⟩ : ∃d,y=x+d := ⟨y-x,by omega⟩
    exact aux _ _
  · obtain ⟨d,rfl⟩ : ∃d,x=y+d := ⟨x-y,by omega⟩
    have a := aux y d
    have eq : 2*(y+d)*y=2*y*(y+d) := by ac_rfl
    rw [eq,Nat.add_comm ((y+d)^2)]
    exact a

private theorem mixed (x : Nat) (xs : List Nat) : 2*x*xs.sum≤xs.length*x^2+squares xs := by
  induction xs with
  | nil => simp [squares]
  | cons y ys ih =>
    have pair := paired x y
    change 2*x*(y+ys.sum)≤(ys.length+1)*x^2+(y^2+squares ys)
    rw [Nat.mul_add (2*x) y ys.sum,Nat.succ_mul ys.length (x^2)]
    omega

/-- Exact natural-number Cauchy–Schwarz for the lengths of the smooth
stretches, including the empty family. -/
theorem cauchy (xs : List Nat) : xs.sum^2≤xs.length*squares xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have cross := mixed x xs
    change (x+xs.sum)^2≤(xs.length+1)*(x^2+squares xs)
    have eq : (x+xs.sum)^2=x^2+2*x*xs.sum+xs.sum^2 := by grind only
    rw [eq,Nat.succ_mul xs.length (x^2+squares xs),Nat.mul_add xs.length (x^2) (squares xs)]
    omega

/-- A partition of m gaps into b exceptional positions and at most b+1
smooth stretches yields a reciprocal exceptional-count lower bound. The
second term handles blocks where over half of the positions are bad. -/
theorem inverse_budget (m b : Nat) (lengths : List Nat) (total : b+lengths.sum=m)
    (many : lengths.length≤b+1) :
    m^2≤4*(b+1)*squares lengths+2*(b+1)*m := by
  have cs := Nat.le_trans (cauchy lengths) (Nat.mul_le_mul_right (squares lengths) many)
  by_cases good : m≤2*lengths.sum
  · have e : (2*lengths.sum)^2=4*lengths.sum^2 := by grind only
    have bound := Nat.pow_le_pow_left good 2
    rw [e] at bound
    have cost := Nat.mul_le_mul_left 4 cs
    rw [←Nat.mul_assoc] at cost
    omega
  · have mm : m≤2*(b+1) := by omega
    have cap := Nat.mul_le_mul_right m mm
    have eq : m*m=m^2 := by grind only
    rw [eq] at cap
    omega

end Erdos41.StretchCounting
#print axioms Erdos41.StretchCounting.cauchy
#print axioms Erdos41.StretchCounting.inverse_budget
