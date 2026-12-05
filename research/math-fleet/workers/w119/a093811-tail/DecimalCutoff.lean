prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Power2

namespace A093811.DecimalCutoff

/-- A width-wise estimate with integral numerator p and denominator q. -/
def DecadeEstimate (f : Nat → Nat) (p q : Nat) : Prop :=
  ∀ k n : Nat, n < 10^(k+1) → q*f n < p*9^(k+2)

/-- One comparison of powers propagates through all later decimal decades. -/
theorem strict_after {f : Nat → Nat} {p q b n : Nat} (envelope : DecadeEstimate f p q)
    (threshold : p*9^(b+2) ≤ q*n)
    (crossover : p*9^((b+1)+2) ≤ q*10^(b+1)) : f n < n := by
  have stable (j : Nat) : p*9^((b+1+j)+2) ≤ q*10^(b+1+j) := by
    calc
      _ = (p*9^((b+1)+2))*9^j := by
        rw [show (b+1+j)+2=((b+1)+2)+j by omega, Nat.pow_add, Nat.mul_assoc]
      _ ≤ (q*10^(b+1))*10^j :=
        Nat.mul_le_mul crossover (Nat.pow_le_pow_left (by decide : 9≤10) j)
      _ = _ := by rw [Nat.pow_add 10 (b+1) j, Nat.mul_assoc]
  have shrink : ∀ j, n < 10^(b+1+j) → q*f n < q*n := by
    intro j
    induction j with
    | zero =>
      intro h
      exact Nat.lt_of_lt_of_le (envelope b n h) threshold
    | succ j ih =>
      intro h
      by_cases earlier : n < 10^(b+1+j)
      · exact ih earlier
      · have low : 10^(b+1+j) ≤ n := by omega
        exact Nat.lt_of_lt_of_le (envelope (b+1+j) n h)
          (Nat.le_trans (stable j) (Nat.mul_le_mul_left q low))
  have outer : n < 10^(b+1+n) := Nat.lt_of_lt_of_le n.lt_two_pow_self
    (Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤10) n)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  exact Nat.lt_of_mul_lt_mul_left (shrink n outer)

/-- The coefficient-one estimate yields a concrete bound inside the previous decade. -/
theorem coefficient_one {f : Nat → Nat} (envelope : DecadeEstimate f 1 1)
    {n : Nat} (hn : 9^43 ≤ n) : f n < n := by
  apply strict_after (b:=41) envelope
  · simpa only [Nat.one_mul] using hn
  · decide +kernel

/-- The stronger five-sixths estimate gives the ceiling of 5·9^41/6. -/
theorem five_sixths {f : Nat → Nat} (envelope : DecadeEstimate f 5 6)
    {n : Nat} (hn : 1108566220607594424870624076547874732008 ≤ n) : f n < n := by
  apply strict_after (b:=39) envelope
  · exact Nat.le_trans (by decide +kernel) (Nat.mul_le_mul_left 6 hn)
  · decide +kernel

#print axioms strict_after
#print axioms coefficient_one
#print axioms five_sixths
end A093811.DecimalCutoff
