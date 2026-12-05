module

prelude
public import BitSieveData
public import Init.Data.List.Range
public import Init.Omega
import Init.RCases

@[expose] public section
namespace A154258.Bits

/-- Every divisor in the tested range of a marked integer must be that integer. -/
theorem tested_divisor_eq {P B qs p q : Nat} (hq : 2 ≤ q) (hql : q < qs)
    (checked : (List.range qs).all (factorTest P B) = true)
    (hb : p ≤ B) (hp : P.testBit p = true) (hd : q ∣ p) : q=p := by
  have hmem : q ∈ List.range qs := by
    rw [List.range_eq_range']
    exact List.mem_range'.mpr ⟨q,hql,by simp⟩
  have htest := List.all_eq_true.mp checked q hmem
  have hnq : ¬ q<2 := Nat.not_lt.mpr hq
  simp only [factorTest, if_neg hnq, decide_eq_true_eq] at htest
  have hm := (PrimeMask.testBit_mask_of_lt (by omega : 0<q)
    (Nat.lt_of_le_of_lt hb htest.1)).2 hd
  exact only_factor_bit htest.2 hp hm

/-- Every factorization of a marked integer has a unit factor. All inputs and
this proof use only core natural-number arithmetic. -/
theorem unit_factor_of_mark {P B qs p : Nat} (hp2 : 2 ≤ p) (hcut : B < qs^2)
    (checked : (List.range qs).all (factorTest P B) = true)
    (hb : p ≤ B) (hp : P.testBit p = true) (a b : Nat) (hab : a*b=p) :
    a=1 ∨ b=1 := by
  cases Nat.eq_zero_or_pos a with
  | inl ha => rw [ha, Nat.zero_mul] at hab; omega
  | inr ha =>
    cases Nat.eq_zero_or_pos b with
    | inl hzero => rw [hzero, Nat.mul_zero] at hab; omega
    | inr hpos =>
      cases Nat.lt_or_ge a 2 with
      | inl h => exact Or.inl (by omega)
      | inr ha2 =>
        cases Nat.lt_or_ge b 2 with
        | inl h => exact Or.inr (by omega)
        | inr hb2 =>
          cases Nat.lt_or_ge a qs with
          | inl hal =>
            have h := tested_divisor_eq ha2 hal checked hb hp (show a∣p from ⟨b,hab.symm⟩)
            apply Or.inr
            exact Nat.eq_of_mul_eq_mul_left ha (by simpa [Nat.mul_one] using hab.trans h.symm)
          | inr hal =>
            have hbl : b < qs := by
              cases Nat.lt_or_ge b qs with
              | inl h => exact h
              | inr h =>
                have hle := Nat.mul_le_mul hal h
                rw [show qs^2=qs*qs by rw [Nat.pow_succ, Nat.pow_one]] at hcut
                omega
            have h := tested_divisor_eq hb2 hbl checked hb hp
              (show b∣p from ⟨a,by simpa [Nat.mul_comm] using hab.symm⟩)
            apply Or.inl
            apply Nat.eq_of_mul_eq_mul_left hpos
            simpa [Nat.mul_one, Nat.mul_comm b a] using hab.trans h.symm

end A154258.Bits

#print axioms A154258.Bits.tested_divisor_eq
#print axioms A154258.Bits.unit_factor_of_mark
