prelude
import HeadCore
import Init.Data.Nat.Div.Basic

namespace A093811.ThreeDigitEnvelope

theorem quotient_constant {a q first last value : Nat} (low : first≤q) (high : q≤last)
    (lowerBound : value*last≤a) (upperBound : a<(value+1)*first) : a/q=value :=
  Nat.div_eq_of_lt_le (Nat.le_trans (Nat.mul_le_mul_left value high) lowerBound)
    (Nat.lt_of_lt_of_le upperBound (Nat.mul_le_mul_left (value+1) low))

theorem constant_segment (a b s k value : Nat)
    (each : ∀ q : Nat, s<q → q≤s+k → localCap (a/q) (b/q-a/q)=value) :
    intervalSum a b (s+k)=intervalSum a b s+k*value := by
  induction k with
  | zero => simp
  | succ k ih =>
    have before := ih (fun q hq last => each q hq (by omega))
    have endpoint := each (s+k+1) (by omega) (by omega)
    change intervalSum a b (s+k) + localCap (a/(s+k+1)) (b/(s+k+1)-a/(s+k+1)) = _
    rw [before,endpoint,Nat.succ_mul,Nat.add_assoc]

theorem quotient_segment (a b s k l h v : Nat)
    (aLo : l*(s+k)≤a) (aHi : a<(l+1)*(s+1))
    (bLo : h*(s+k)≤b) (bHi : b<(h+1)*(s+1))
    (cap : localCap l (h-l)=v) : intervalSum a b (s+k)=intervalSum a b s+k*v := by
  apply constant_segment
  intro q lower upper
  have aeq := quotient_constant (by omega : s+1≤q) upper aLo aHi
  have beq := quotient_constant (by omega : s+1≤q) upper bLo bHi
  simpa only [aeq,beq] using cap

theorem point_segment (y M : Nat) : sumAt y M=intervalSum y y M := by
  induction M with
  | zero => rfl
  | succ M ih => simp only [sumAt,intervalSum,Nat.sub_self,localCap,ih]

#print axioms quotient_segment
end A093811.ThreeDigitEnvelope
