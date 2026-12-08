module
prelude
public import CapValue
public import FlagSound
public import HeaderFixedCases
@[expose] public section
namespace WitegPruneArithmetic
theorem ratio_lt {a b : Ratio} (ha : 0<a.den) (hb : 0<b.den)
    (lt : a.num*b.den < b.num*a.den) : a.value < b.value := by
  have toDiv (c : Ratio) : c.value = (c.num:Rat)/c.den := Rat.mkRat_eq_div _ _
  rw [toDiv,toDiv]
  have ap := Rat.natCast_pos.mpr ha
  have bp := Rat.natCast_pos.mpr hb
  rw [← Rat.mul_lt_mul_right (Rat.mul_pos ap bp)]
  have left : (a.num : Rat) / a.den * ((a.den : Rat) * b.den) = (a.num : Rat)*b.den := by
    rw [← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt ap)]
  have right : (b.num : Rat) / b.den * ((a.den : Rat) * b.den) = (b.num : Rat)*a.den := by
    rw [Rat.mul_comm (a.den : Rat) (b.den : Rat),← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt bp)]
  rwa [left,right,← Rat.natCast_mul,← Rat.natCast_mul,Rat.natCast_lt_natCast]

end WitegPruneArithmetic

namespace WitegRow5849
open WitegForest WitegPrimePoolCover WitegPruneArithmetic

theorem upperFlag_rat {s : State} (flag : upperFlag s = true) (sd : 0<s.ratio.den) :
    ∃ l ∈ WitegPruneRow5849.levels, ∃ b ∈ l.blocks, ∃ es : List (List Entry),
      2^l.exponent = effective s ∧ b.floors.map Prod.fst = s.tags ∧
      checkedFloors WitegPruneRow5849.cfg.w (effective s) (2^WitegPruneRow5849.cfg.zExp)
        s.tags es b.floors = true ∧
      mkRat s.ratio.num s.ratio.den * (blockCap l b).value < WitegPruneArithmetic.target.value := by
  obtain ⟨l,hl,b,hb,es,hL,htags,cert,strict⟩ := upperFlag_sound flag
  refine ⟨l,hl,b,hb,es,hL,htags,cert,?_⟩
  have cap_pos := (Bool.and_eq_true_iff.mp (blockCap_pos WitegPruneRow5849.checked.2.2.1 hl hb)).2
  let a : Ratio := ⟨s.ratio.num,s.ratio.den⟩
  have bound := ratio_lt (a:=a.mul (blockCap l b)) (b:=WitegPruneArithmetic.target)
    (Nat.mul_pos sd (of_decide_eq_true cap_pos)) (by decide) strict
  rw [Ratio.value_mul] at bound
  exact bound

theorem runtime_price :
    WitegPruneRow5849.cfg.baseTail.value =
      mkRat (runtimeConfig WitegPruneRow5849.cfg).base.num (runtimeConfig WitegPruneRow5849.cfg).base.den *
      mkRat (runtimeConfig WitegPruneRow5849.cfg).tailCap.num (runtimeConfig WitegPruneRow5849.cfg).tailCap.den :=
  runtime_value (by decide +kernel) (by decide +kernel) WitegHeaderCases.fixed_5849.1

#print axioms upperFlag_rat
#print axioms runtime_price
end WitegRow5849
