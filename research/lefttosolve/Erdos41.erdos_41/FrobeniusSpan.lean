module

prelude
public import Init

@[expose] public section
namespace Erdos41.FrobeniusSpan

private theorem separated {q a b c : Nat} (hab : a < b) (hc : c < q) :
    q*a + c < q*b := calc
  q*a + c < q*a + q := Nat.add_lt_add_left hc _
  _ = q*(a+1) := (Nat.mul_succ q a).symm
  _ ≤ q*b := Nat.mul_le_mul_left q hab

/-- Two base-q two-digit numbers below a larger cyclic modulus have unique digits. -/
theorem no_short_quadruple {q m a b c d : Nat}
    (hm : q*q ≤ m) (ha : a < q) (hb : b < q) (hc : c < q) (hd : d < q)
    (h : (q*a+c)%m = (q*b+d)%m) : a=b ∧ c=d := by
  have h₁ := Nat.lt_of_lt_of_le (separated ha hc) hm
  have h₂ := Nat.lt_of_lt_of_le (separated hb hd) hm
  rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at h
  have same : a=b := by
    by_cases H : a<b
    · have hlt := separated H hc
      omega
    · by_cases H' : b<a
      · have hlt := separated H' hd
        omega
      · omega
  subst b
  exact ⟨rfl, Nat.add_left_cancel h⟩

end Erdos41.FrobeniusSpan
#print axioms Erdos41.FrobeniusSpan.no_short_quadruple
