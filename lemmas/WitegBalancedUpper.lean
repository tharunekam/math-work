prelude
import WitegBalance
import WitegFractionRat
import Init.Data.AC

namespace WitegBalance
open WitegForest Fraction

theorem value_nonnegative (x : Fraction) : 0 ≤ value x := by
  unfold value
  rw [← Rat.divInt_ofNat]
  exact Rat.divInt_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

/-- The true divisor-product invariant, expressed as a rational identity
in the same order as the actual donor and repeated-prime multipliers. -/
theorem rational_balance {r : Fraction} {ps : List Nat} {m d a b : Nat}
    (h : Balanced r ps m d a b) :
    value r * (value (Fraction.product (ps.map donorFactor)) * value ⟨m,d⟩) =
      value ⟨a,b⟩ := by
  have rrep : Represents r r.num r.den := ⟨h.ratio.stored_pos,h.ratio.stored_pos,rfl⟩
  have rest := selected_ratio ps h.positive
  have multiplier : Represents (⟨m,d⟩ : Fraction) m d := ⟨h.denominator,h.denominator,rfl⟩
  have prod := mul_rep rrep (mul_rep rest multiplier)
  have ref : Represents (r.mul ((Fraction.product (ps.map donorFactor)).mul ⟨m,d⟩)) a b := by
    apply transfer prod h.targetDenominator
    calc
      _ = r.num*(ps.map Nat.succ).prod*m*b := by ac_rfl
      _ = a*r.den*ps.prod*d := cross h
      _ = _ := by ac_rfl
  have hpos := (mul_rep rest multiplier).stored_pos
  rw [← value_mul rest.stored_pos h.denominator, ← value_mul h.ratio.stored_pos hpos]
  exact value_eq_mkRat ref

/-- A strict upper-certificate cross product cannot occur in a balanced
state once the certified multiplier bounds the true residual multiplier. -/
theorem excludes_upper {r cap : Fraction} {ps : List Nat} {m d a b : Nat}
    (h : Balanced r ps m d a b) (capPos : 0 < cap.den)
    (ceiling : value (Fraction.product (ps.map donorFactor)) * value ⟨m,d⟩ ≤ value cap) :
    ¬ r.num * cap.num * b < a * (r.den * cap.den) := by
  intro below
  have rrep : Represents r r.num r.den := ⟨h.ratio.stored_pos,h.ratio.stored_pos,rfl⟩
  have caprep : Represents cap cap.num cap.den := ⟨capPos,capPos,rfl⟩
  have targetRep : Represents (⟨a,b⟩ : Fraction) a b := ⟨h.targetDenominator,h.targetDenominator,rfl⟩
  have num := (lt_iff (mul_rep rrep caprep) targetRep).mpr below
  have val := (value_lt (mul_rep rrep caprep).stored_pos h.targetDenominator).mp num
  rw [value_mul h.ratio.stored_pos capPos,← rational_balance h] at val
  exact Rat.not_le.mpr val (Rat.mul_le_mul_of_nonneg_left ceiling (value_nonnegative r))

end WitegBalance
