prelude
import WitegDispatchPos
import WitegOrdinaryTerminals
import WitegCapacityBound
import WitegBalanceLower
import WitegRecordedBlock
import WitegRepeatedUpper

namespace WitegDispatchSound
open WitegDispatchPos
open WitegForest WitegGenuineDispatch WitegRecordedBlock WitegTagCancellation WitegRefinedPrices
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

/-- The executable upper test cannot fire at a genuine state with a certified endpoint bound. -/
theorem upper (mode : Mode) {w e z m d : Nat} {s : State} {ps : List Nat} {stripped : Nat→Nat}
    (ok : (makeConfig w e mode).valid=true) (hz : 2^e≤z) (strict : d<m)
    (live : Live (makeConfig w e mode) z m d stripped s ps)
    (ep : product (fun p => if stripped p=1 then cap (max 2 p) else 1) ps ≤ Fraction.value (terminalCap (makeConfig w e mode) (lowerAt s)))
    (repeated : mkRat m d ≤ Fraction.value (makeConfig w e mode).base) :
    let c := makeConfig w e mode
    let L := lowerAt s
    (Fraction.product [s.ratio,c.base,terminalCap c L,capacity c L s.tags]).lt target = false := by
  let c := makeConfig w e mode
  let L := lowerAt s
  let R := Fraction.value s.ratio
  let T := Fraction.value (terminalCap c L)
  let C := Fraction.value (capacity c L s.tags)
  let B := Fraction.value c.base
  let mult := mkRat m d
  let factors := [s.ratio,c.base,terminalCap c L,capacity c L s.tags]
  have hw := ((ConfigBudget.valid_iff w e mode).mp ok).1
  have hL : 2≤L := Nat.le_trans (by have := live.large; omega) (Nat.le_max_left ..)
  have cut (q) (hq : q∈ps) : L≤q := WitegBalanceJump.covers live.balance strict (by decide) (fun q hq => (live.ground q hq).1) q hq
  have evenL : L%2=0 := WitegBalanceJump.even_cutoff (by have := live.large; omega) live.even
  have tagpos (q) (hq : q∈s.tags) := (live.resources q (List.mem_append_left _ hq)).1
  have pos (x) (hx : x∈factors) : 0<x.den := by
    simp only [factors,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact live.balance.ratio.stored_pos
    · exact base_pos w e mode (by omega)
    · exact (terminalCap_value c hL (ConfigBudget.corrected_budget w e mode ok).1).1
    · exact capacity_pos c L s.tags hL tagpos
  have p := pending_le_capacity c stripped (z:=z) hL evenL hw live.pool live.sizes
    (fun q hq => (live.resources q hq).2) live.ledger (by
      intro q hq
      obtain ⟨_,perm,k,i,j,hk,odd,eq⟩ := live.ground q hq
      exact ⟨cut q hq,perm,k,i,j,hk,odd,eq,fun _ => Nat.le_trans (Nat.min_le_right ..) hz⟩)
  have ep_bound : product (fun p => ratio (max 2 p)) ps ≤ C*T :=
    Rat.le_trans p (Rat.mul_le_mul_of_nonneg_left ep (nonnegative _ _))
  have rb : R * product (fun p => ratio (max 2 p)) ps * mult = Fraction.value target :=
    exact_balance live.balance (fun p hp => live.sizes p (List.mem_append_right _ hp))
  have actual : Fraction.value target ≤ R*(B*(T*C)) := calc
    _ = R*product (fun p => ratio (max 2 p)) ps*mult := rb.symm
    _ ≤ R*(C*T)*mult := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left ep_bound (nonnegative _ _)) (nonnegative m d)
    _ ≤ R*(C*T)*B := Rat.mul_le_mul_of_nonneg_left repeated
      (Rat.mul_nonneg (nonnegative _ _) (Rat.mul_nonneg (nonnegative _ _) (nonnegative _ _)))
    _ = _ := by ac_rfl
  have price : Fraction.value (Fraction.product factors) = R*(B*(T*C)) := by
    rw [Fraction.value_product factors pos]
    simp only [factors,Fraction.ratProduct,Rat.mul_one,R,T,C,B]
  change (Fraction.product factors).lt target=false
  cases h : (Fraction.product factors).lt target with
  | false => rfl
  | true =>
    have lt := (Fraction.value_lt (Fraction.product_rep factors pos).stored_pos (by decide : 0<target.den)).mp h
    exact False.elim ((Rat.not_le.mpr lt) (price.symm ▸ actual))

#print axioms upper
end WitegDispatchSound
