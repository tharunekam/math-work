import Init
namespace W153.Independent

private theorem sq_nonneg (a:Int) : 0≤a^2 := by
  by_cases h : 0≤a
  · have := Int.mul_nonneg h h; grind
  · have := Int.mul_nonneg (show 0≤ -a by omega) (show 0≤ -a by omega); grind

theorem coordinate_box (a b:Int) (n:Nat) (hn:a^2+b^2=(n:Int)) :
    (-(n:Int)-1≤a ∧ a≤(n:Int)+1) ∧ (-(n:Int)-1≤b ∧ b≤(n:Int)+1) := by
  have h₁:=sq_nonneg (a-1)
  have h₂:=sq_nonneg (a+1)
  have h₃:=sq_nonneg (b-1)
  have h₄:=sq_nonneg (b+1)
  have h₅:=sq_nonneg a
  have h₆:=sq_nonneg b
  grind

#print axioms coordinate_box
end W153.Independent
