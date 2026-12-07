module
prelude
public import Init.Omega
public import Init.ByCases
public import Init.Data.Nat.Lemmas
public section
namespace SunA154258.PowerWidth

/-- The integer midpoint of the two odd factors has this exact square. -/
theorem midpoint_product (p v : Nat) : p*(p+v+v)+v^2=(p+v)^2 := by
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul]
  rw [Nat.mul_comm v p]
  omega

/-- If two square bands overlap with perturbations of size at most B,
the larger center cannot exceed the first center k when B≤k. -/
theorem band_bounds_center {n k l h j v w B : Nat} (large : B≤k)
    (smallShift : h≤B) (smallGap : w≤B)
    (first : n+v=k*k+h) (second : n+w=l*l+j) : l≤k := by
  by_cases lt : k<l
  · have le : k+1≤l := by omega
    have sq := Nat.mul_le_mul le le
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at sq
    omega
  · omega

/-- Recover the center, shift and squared half-gap from an input when
the admissible shifts are mutually separated by more than T. -/
theorem recover_center_shift_gap {n k l h j v w B T : Nat}
    (bk : B≤k) (bl : B≤l) (hb : h≤B) (jb : j≤B)
    (vb : v≤B) (wb : w≤B) (vt : v≤T) (wt : w≤T)
    (sep : h=j ∨ h+T<j ∨ j+T<h)
    (first : n+v=k*k+h) (second : n+w=l*l+j) :
    k=l ∧ h=j ∧ v=w := by
  have kl := band_bounds_center bk hb wb first second
  have lk := band_bounds_center bl jb vb second first
  have center : k=l := by omega
  subst l
  refine ⟨rfl, ?_⟩
  omega

theorem factors_from_sum_and_gap {p q r s : Nat} (pq : p≤q) (rs : r≤s)
    (sum : p+q=r+s) (gap : q-p=s-r) : p=r ∧ q=s := by omega

#print axioms midpoint_product
#print axioms band_bounds_center
#print axioms recover_center_shift_gap
#print axioms factors_from_sum_and_gap
end SunA154258.PowerWidth
