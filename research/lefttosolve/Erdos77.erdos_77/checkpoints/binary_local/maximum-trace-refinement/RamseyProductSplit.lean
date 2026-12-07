import Mathlib.Data.Nat.Basic

namespace Erdos77PascalModel

structure ConstructionRules (F : ℕ → ℕ → ℕ → Prop) : Prop where
  red {a b c d m n} : F a b m → F c d n → F (a+c) (max b d) (m+n)
  blue {a b c d m n} : F a b m → F c d n → F (max a c) (b+d) (m+n)
  product {a b c d m n} : F a b m → F c d n → F (a*c) (b*d) (m*n)

theorem product_split_mass (m n u v x y : ℕ) (hm : m≤u+v+1) (hn : n≤x+y+1) :
    m*n≤(u*n+x)+(v*n+y)+1 := by
  have bound := Nat.mul_le_mul_right n hm
  simp only [Nat.add_mul,Nat.one_mul] at bound
  omega

/-- The two lower-capacity witnesses for a full lexicographic product.
Their masses suffice for the Pascal estimate with its single additive one. -/
theorem product_split_witness {F : ℕ → ℕ → ℕ → Prop} (rules : ConstructionRules F)
    {a b c d m n u v x y : ℕ} (ap : 0<a) (bp : 0<b) (cp : 0<c) (dp : 0<d)
    (J : F c d n) (gR : F (a-1) b u) (gB : F a (b-1) v)
    (jR : F (c-1) d x) (jB : F c (d-1) y) (hm : m≤u+v+1) (hn : n≤x+y+1) :
    ∃ U V : ℕ, F (a*c-1) (b*d) U ∧ F (a*c) (b*d-1) V ∧ m*n≤U+V+1 := by
  have ac : c≤a*c := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right c (show 1≤a from ap)
  have bd : d≤b*d := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right d (show 1≤b from bp)
  have capR : (a-1)*c+(c-1)=a*c-1 := by rw [Nat.sub_mul,Nat.one_mul]; omega
  have capB : (b-1)*d+(d-1)=b*d-1 := by rw [Nat.sub_mul,Nat.one_mul]; omega
  have red := rules.red (rules.product gR J) jR
  have blue := rules.blue (rules.product gB J) jB
  rw [capR,max_eq_left bd] at red
  rw [capB,max_eq_left ac] at blue
  exact ⟨_,_,red,blue,product_split_mass m n u v x y hm hn⟩

end Erdos77PascalModel

#print axioms Erdos77PascalModel.product_split_mass
#print axioms Erdos77PascalModel.product_split_witness
