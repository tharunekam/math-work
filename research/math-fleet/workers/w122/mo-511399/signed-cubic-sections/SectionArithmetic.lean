import Init
namespace SectionArithmetic

theorem necessary_divisor {g a b c x u v N : Int} (ga : g ∣ a) (gb : g ∣ b)
    (root : a*x*x + b*x + c = 0) (bezout : u*g+v*c = N) : g ∣ N := by
  obtain ⟨aa,ha⟩ := ga
  obtain ⟨bb,hb⟩ := gb
  have ef : g*(aa*x*x+bb*x) + c=0 := by
    rw [ha,hb] at root
    simpa only [Int.mul_add,Int.mul_assoc] using root
  have ce : c = -(g*(aa*x*x+bb*x)) := by omega
  rw [← bezout,ce]
  refine ⟨u-v*(aa*x*x+bb*x),?_⟩
  rw [Int.mul_sub,Int.mul_neg,Int.sub_eq_add_neg]
  ac_rfl

theorem isolated_square {u q : Nat} (lo : (q-1)*(q-1)<u*u)
    (hi : u*u<(q+1)*(q+1)) : u=q := by
  by_cases h : u<q
  · have m : u≤q-1 := by omega
    have b := Nat.mul_le_mul m m
    omega
  · by_cases k : q<u
    · have m : q+1≤u := by omega
      have b := Nat.mul_le_mul m m
      omega
    · omega

#print axioms necessary_divisor
#print axioms isolated_square
end SectionArithmetic
