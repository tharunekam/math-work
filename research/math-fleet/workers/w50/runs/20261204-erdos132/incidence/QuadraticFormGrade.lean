module

public import Init.Grind
public import Init.Omega

public section

namespace Erdos132.QuadraticFormGrade

private theorem square_mod_four (z : Int) : z^2%4=if z%2=0 then 0 else 1 := by
  by_cases e : z%2=0
  · have h : z=2*(z/2) := by omega
    have expr : z^2=4*((z/2)^2) := by grind
    rw [if_pos e]
    omega
  · have h : z=2*(z/2)+1 := by omega
    have expr : z^2=4*((z/2)^2+z/2)+1 := by grind
    rw [if_neg e]
    omega

private theorem val_of_two_mod_four (v : Int → Nat)
    (odd : ∀ z : Int, z%2≠0 → v z=0)
    (twice : ∀ z : Int, z≠0 → v (z*2)=v z+1)
    (z : Int) (h : z%4=2) : v z=1 := by
  have eq : z=(z/2)*2 := by omega
  have ho : (z/2)%2≠0 := by omega
  have nz : z/2≠0 := by omega
  calc v z = v ((z/2)*2) := congrArg v eq
       _ = v (z/2)+1 := twice _ nz
       _ = 1 := by rw [odd _ ho]

/-- Any dyadic order taking odd inputs to zero and increasing by one on
doubling has the same value on these two diagonal integral forms. -/
theorem weighted_grade_for (v : Int → Nat)
    (odd : ∀ z : Int, z%2≠0 → v z=0)
    (twice : ∀ z : Int, z≠0 → v (z*2)=v z+1)
    (c a b : Int) (na : a^2+(4*c+1)*b^2≠0) (nb : a^2+b^2≠0) :
    v (a^2+(4*c+1)*b^2)=v (a^2+b^2) := by
  by_cases e : a%2=0 ∧ b%2=0
  · let x:=a/2
    let y:=b/2
    have hx : a=2*x := by dsimp [x]; omega
    have hy : b=2*y := by dsimp [y]; omega
    have fa : a^2+(4*c+1)*b^2=(x^2+(4*c+1)*y^2)*2*2 := by grind
    have fb : a^2+b^2=(x^2+y^2)*2*2 := by grind
    have n1 : x^2+(4*c+1)*y^2≠0 := by intro h; simp [fa,h] at na
    have n2 : x^2+y^2≠0 := by intro h; simp [fb,h] at nb
    have quad (t : Int) (ht : t≠0) : v (t*2*2)=v t+2 := by
      rw [twice _ (by omega),twice _ ht]
    rw [fa,fb,quad _ n1,quad _ n2,weighted_grade_for v odd twice c x y n1 n2]
  · have eq : a^2+(4*c+1)*b^2=a^2+b^2+4*(c*b^2) := by grind
    have sa:=square_mod_four a
    have sb:=square_mod_four b
    have rems : (a^2+b^2)%4=1 ∨ (a^2+b^2)%4=2 := by
      split at sa <;> split at sb <;> omega
    rcases rems with h|h
    · rw [odd _ (by omega),odd _ (by omega)]
    · rw [val_of_two_mod_four v odd twice _ (by omega),val_of_two_mod_four v odd twice _ h]
termination_by a.natAbs+b.natAbs
decreasing_by
  have ax := congrArg Int.natAbs hx
  have by' := congrArg Int.natAbs hy
  simp [Int.natAbs_mul] at ax by'
  have pos : x.natAbs+y.natAbs≠0 := by
    intro no
    have zx : x=0 := Int.natAbs_eq_zero.mp (by omega)
    have zy : y=0 := Int.natAbs_eq_zero.mp (by omega)
    simp [zx,zy] at n2
  omega

end Erdos132.QuadraticFormGrade

#print axioms Erdos132.QuadraticFormGrade.weighted_grade_for
