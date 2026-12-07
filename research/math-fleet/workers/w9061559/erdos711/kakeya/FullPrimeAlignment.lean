prelude
import Init.Data.Nat.Div.Basic
import Init.Omega

namespace Kakeya711

/-- After the next crossing of q, all H possible hit slots of a positive
direction r are within a single progression of length ceiling((H+q)/r).
The start a is the representative of the transformed progression. -/
theorem fullPrimeAlignment {a q r H k : Nat} (ha : a<q) (hr : 0<r)
    (span : q+H≤k*r) :
    ∃ t₀ u : Nat, u<r ∧ a+t₀*r=q+u ∧
      ∀ j : Nat, u+j*r<H → t₀+j<k := by
  let w := (q-a-1)/r
  let u := r-1-(q-a-1)%r
  have recov := Nat.div_add_mod (q-a-1) r
  have rem := Nat.mod_lt (q-a-1) hr
  have phase : a+(w+1)*r=q+u := by
    simp only [Nat.add_mul,Nat.one_mul,w,u]
    rw [Nat.mul_comm ((q-a-1)/r) r]
    omega
  refine ⟨w+1,u,by dsimp [u]; omega,phase,?_⟩
  intro j hj
  have lhs : (w+1+j)*r+ a=q+(u+j*r) := by
    rw [Nat.add_mul (w+1) j r]
    omega
  have prod : (w+1+j)*r<k*r := by omega
  apply Nat.lt_of_not_ge
  intro contrary
  exact Nat.not_le_of_gt prod (Nat.mul_le_mul_right r contrary)

end Kakeya711

#print axioms Kakeya711.fullPrimeAlignment
