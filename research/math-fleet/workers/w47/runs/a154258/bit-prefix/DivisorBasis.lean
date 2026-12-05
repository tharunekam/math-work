module

prelude
public import BitSieveData
public import GeometricMask
public import Init.Data.List.Range
import Init.Data.Nat.Lemmas
import Init.Data.Int.Pow
import Init.RCases

@[expose] public section
namespace A154258.Bits

def geometricTest (P B q : Nat) : Bool :=
  if q < 2 then true else
    let k := B.log2 + 1 - q.log2
    decide (B < q*2^k ∧ ((P &&& ((2^(q*2^k)-1)/(2^q-1))) ||| 2^q) = 2^q)

theorem geometricTest_eq (P B q : Nat) : geometricTest P B q = factorTest P B q := by
  cases Nat.lt_or_ge q 2 with
  | inl h => simp [geometricTest,factorTest,h]
  | inr h => simp [geometricTest,factorTest,Nat.not_lt.mpr h,
      PrimeMask.mask_eq_div (q := q) (by omega)]

def widthTest (B q : Nat) : Bool := decide (q < 2 ∨ B < q*2^(B.log2+1-q.log2))

/-- Large bitmap tests are required only for a list of divisors meeting every
integer in the trial range. Small ordinary divisions verify the meeting condition. -/
theorem all_factors_of_basis (P B qs : Nat) (basis : List Nat)
    (bounded : P < 2^(B+1))
    (widths : (List.range qs).all (widthTest B) = true)
    (meeting : (List.range qs).all (fun q => decide (q<2) ||
      basis.any (fun d => decide (2 ≤ d ∧ d ∣ q))) = true)
    (checks : basis.all (geometricTest P B) = true) :
    (List.range qs).all (factorTest P B) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  cases Nat.lt_or_ge q 2 with
  | inl h => simp [factorTest,h]
  | inr h =>
    have hnot := Nat.not_lt.mpr h
    have hw := List.all_eq_true.mp widths q hq
    simp only [widthTest,decide_eq_true_eq,hnot,false_or] at hw
    have hm := List.all_eq_true.mp meeting q hq
    simp only [hnot,decide_false,Bool.false_or,List.any_eq_true,decide_eq_true_eq] at hm
    obtain ⟨d,hd,hd2,hdq⟩ := hm
    have hc := List.all_eq_true.mp checks d hd
    rw [geometricTest_eq] at hc
    simp only [factorTest,if_neg (Nat.not_lt.mpr hd2),decide_eq_true_eq] at hc
    simp only [factorTest,if_neg hnot,decide_eq_true_eq, hw,true_and]
    apply Nat.eq_of_testBit_eq
    intro i
    cases heq : (2^q).testBit i with
    | true => simp [Nat.testBit_or,heq]
    | false =>
      simp only [Nat.testBit_or,Nat.testBit_and,heq,Bool.or_false]
      cases hP : P.testBit i with
      | false => rfl
      | true =>
        cases hmask : (PrimeMask.mask q (B.log2+1-q.log2)).testBit i with
        | false => rfl
        | true =>
          have hi : i ≤ B := by
            cases Nat.lt_or_ge B i with
            | inr hh => exact hh
            | inl hh =>
              have hh' := Nat.pow_le_pow_right (by decide : 0<2) (by omega : B+1 ≤ i)
              have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bounded hh')
              simp [hP] at hz
          have hqi := ((PrimeMask.testBit_mask q (by omega) _ i).mp hmask).1
          have hdmark := (PrimeMask.testBit_mask_of_lt (Nat.lt_of_lt_of_le (by decide : 0<2) hd2)
            (Nat.lt_of_le_of_lt hi hc.1)).2 (Nat.dvd_trans hdq hqi)
          have he := only_factor_bit hc.2 hP hdmark
          have hpos : 0<i := by omega
          have hle := Nat.le_of_dvd hpos hqi
          have hle' := Nat.le_of_dvd (by omega : 0<q) hdq
          have hiq : i=q := by omega
          rw [hiq] at heq
          simp at heq

end A154258.Bits

#print axioms A154258.Bits.all_factors_of_basis
