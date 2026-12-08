prelude
import WitegRecordedMass
import WitegFractionRat
import WitegBalance
import WitegPruneSound

namespace WitegRecordedBlock
open WitegForest WitegTagCancellation WitegRefinedPrices WitegRecordedMass

abbrev rawValue (r : WitegPruneArithmetic.Ratio) : Rat := mkRat r.num r.den

def endpoints (stripped : Nat → Nat) (pending : List Nat) : Rat :=
  product (fun p => if stripped p=1 then cap (max 2 p) else 1) pending

theorem nonnegative (n d : Nat) : 0 ≤ mkRat n d := by
  by_cases zero : d=0
  · rw [zero,Rat.mkRat_zero]; exact Rat.le_refl
  · have pos : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero zero)
    rw [Rat.mkRat_eq_div]
    apply Rat.le_of_mul_le_mul_right (c:=(d:Rat)) _ pos
    rw [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
    exact Rat.natCast_nonneg

private theorem donor_product (ps : List Nat) (sizes : ∀ p ∈ ps, 2 ≤ p) :
    product (fun p => ratio (max 2 p)) ps = mkRat (ps.map Nat.succ).prod ps.prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have eq : ratio (max 2 p) = mkRat (p+1 : Nat) p := by
      rw [Nat.max_eq_right (sizes p (by simp)),ratio,Rat.mkRat_eq_div]; rfl
    simp only [product,List.map_cons,List.prod_cons,eq,ih (fun q h => sizes q (List.mem_cons_of_mem _ h)),
      Rat.mkRat_mul_mkRat,Int.natCast_mul]

/-- The true scaled balance in the rational domain of the tag and terminal bounds. -/
theorem exact_balance {r : Fraction} {pending : List Nat} {m d a b : Nat}
    (balance : WitegBalance.Balanced r pending m d a b) (sizes : ∀ p ∈ pending, 2 ≤ p) :
    Fraction.value r * product (fun p => ratio (max 2 p)) pending * mkRat m d = mkRat a b := by
  rw [donor_product pending sizes]
  simp only [Fraction.value,Rat.mkRat_mul_mkRat]
  have dp := List.prod_pos_iff_forall_pos_nat.mpr balance.positive
  apply (Rat.mkRat_eq_iff (Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos balance.ratio.stored_pos dp)
    balance.denominator)) (Nat.ne_of_gt balance.targetDenominator)).mpr
  have eq := WitegBalance.cross balance
  simpa only [Int.natCast_mul, Int.mul_assoc] using congrArg (fun n : Nat => (n:Int)) eq

private theorem fold_value (floors : List (Nat × Nat)) (acc : WitegPruneArithmetic.Ratio) :
    rawValue (floors.foldl (fun v pair => v.mul (WitegPruneArithmetic.ceiling pair.2)) acc) =
      rawValue acc * floorProduct floors := by
  induction floors generalizing acc with
  | nil => exact (Rat.mul_one _).symm
  | cons entry rest ih =>
    obtain ⟨q,f⟩ := entry
    have step : rawValue (acc.mul (WitegPruneArithmetic.ceiling f)) = rawValue acc * cap f := by
      change mkRat ((acc.num*(f+1) : Nat) : Int) (acc.den*(f-1)) =
        mkRat acc.num acc.den * cap f
      have ratioEq : cap f = mkRat (f+1 : Nat) (f-1) := by rw [cap,Rat.mkRat_eq_div]; rfl
      rw [ratioEq,Rat.mkRat_mul_mkRat,Int.natCast_mul]
    rw [List.foldl_cons,ih,step,Rat.mul_assoc]
    rfl

theorem block_value (l : WitegPruneArithmetic.Level) (b : WitegPruneArithmetic.Block) :
    rawValue (WitegPruneArithmetic.blockCap l b) = rawValue l.price * floorProduct b.floors :=
  fold_value b.floors l.price

/-- The strict stored comparison in the row's arithmetic certificate is
a strict rational bound, including the positivity required to divide. -/
theorem threshold {r : Fraction} {block : WitegPruneArithmetic.Ratio}
    (positive : 0 < r.den)
    (lt : (r.num*block.num)*target.den < target.num*(r.den*block.den)) :
    Fraction.value r * rawValue block < Fraction.value target := by
  have bp : 0 < block.den := by
    by_cases h : block.den=0
    · rw [h,Nat.mul_zero,Nat.mul_zero] at lt
      omega
    · exact Nat.pos_of_ne_zero h
  let x : Fraction := ⟨r.num*block.num,r.den*block.den⟩
  have under : x.lt target = true := decide_eq_true lt
  have h := (Fraction.value_lt (x:=x) (y:=target) (Nat.mul_pos positive bp) (by decide)).mp under
  simpa only [Fraction.value,rawValue,x,Rat.mkRat_mul_mkRat,Int.natCast_mul] using h

#print axioms exact_balance
#print axioms block_value
#print axioms threshold
end WitegRecordedBlock
