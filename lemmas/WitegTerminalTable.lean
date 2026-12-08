prelude
import WitegTerminalColumns
import WitegRecordedBlock
import WitegRejectedShortPrune
namespace WitegTerminalTable
open WitegForest WitegTerminalColumns WitegTerminalDyadicBound WitegRejectedHorizon WitegRejectedDispatch

structure Column where
  small : List Nat
  major : Rat

/-- Collect the short prime tests once. The stored integers are p+1. -/
def prepare (P : Nat → Bool) (cut : Nat) : Nat → Nat → Column
  | 0, _ => ⟨[],1⟩
  | n+1, x =>
    if cut ≤ x then ⟨[],Fraction.value (bound x)⟩ else
    let next := prepare P cut n (2*x)
    if P (x-1) then ⟨x::next.small,next.major⟩ else next

def eval (L : Nat) (c : Column) : Rat :=
  prodBy (fun x => if L ≤ x-1 then Fraction.value (cost x) else 1) c.small * c.major

theorem eval_eq (P : Nat → Bool) (cut n x L : Nat) :
    eval L (prepare P cut n x) = shortColumn (keep P L) cut n x := by
  induction n generalizing x with
  | zero => simp only [prepare,eval,prodBy,shortColumn,Rat.one_mul]
  | succ n ih =>
    rw [prepare,shortColumn]
    split
    · simp only [eval,prodBy,Rat.one_mul]
    · split
      · rename_i hp
        rw [selected,keep,hp]
        simp only [Bool.true_and,decide_eq_true_eq,eval,prodBy, Rat.mul_assoc]
        rw [← ih,eval]
      · rename_i hp
        have hFalse : P (x-1) = false := Bool.eq_false_iff.mpr hp
        rw [selected,keep,hFalse]
        simp only [Bool.false_and,Bool.false_eq_true,if_false,Rat.one_mul]
        exact ih _

def prepareRow (w e cut : Nat) : List Column :=
  let z := 2^e
  let k := max 100 (z.log2+13)
  let i := max 5 ((z.log2+13)/w.log2)
  ((List.range (i+1)).map (w^·)).map fun wi => prepare (WitegDonorFilter.permitted w) cut k (2*wi)

def tablePrice (tail : Fraction) (cols : List Column) (L : Nat) : Rat :=
  Fraction.value tail * prodBy (eval L) cols

private theorem mapped {α β : Type} (f : β → Rat) (g : α → β) (xs : List α) :
    prodBy f (xs.map g) = prodBy (fun x => f (g x)) xs := by
  induction xs with | nil => rfl | cons x xs ih => simp only [List.map_cons,prodBy,ih]

theorem table_eq (w e cut L : Nat) (mode : Mode) :
    tablePrice (makeConfig w e mode).tailCap (prepareRow w e cut) L = price w e L cut mode := by
  simp only [prepareRow,tablePrice,price,mapped,eval_eq]

theorem table_bound (w e L cut : Nat) (mode : Mode) (hw : 0 < w) (hL : 2 ≤ L) (hc : 4 < cut)
    (hp : 0 < (makeConfig w e mode).tailCap.den) :
    Fraction.value (terminalCap (makeConfig w e mode) L) ≤
      tablePrice (makeConfig w e mode).tailCap (prepareRow w e cut) L := by
  rw [table_eq]
  exact price_bound _ _ _ _ _ hw hL hc hp

/-- Close a literal forest node using upper bounds for both pools. -/
theorem prune (c : Config) (s : State) (d L k : Nat) (t : Rat)
    (hj : jumpOf s = L) (hL : 2 ≤ L) (tp : 0 < c.tailCap.den)
    (up : Fraction.value (terminalCap c L) ≤ t)
    (hr : 0 < s.ratio.den) (hb : 0 < c.base.den)
    (below : Fraction.value s.ratio * (Fraction.value c.base *
      (t * Fraction.value (horizonCap c L s.tags k))) < Fraction.value target) :
    (visit c (d+1) s).unresolved = 0 := by
  apply prune_either c s d L _ _ hj rfl rfl
  have ht := (terminalCap_value c hL tp).1
  have ha : 0 < (capacity c L s.tags).den := by
    rw [capacity_full]
    apply (Fraction.product_rep _ _).stored_pos
    intro x hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    change 0 < max L (max _ _) - 1
    omega
  have allPos : ∀ x ∈ [s.ratio,c.base,terminalCap c L,capacity c L s.tags], 0 < x.den := by
    simp [hr,hb,ht,ha]
  apply (Fraction.value_lt (Fraction.product_rep _ allPos).stored_pos (by decide)).mpr
  rw [Fraction.value_product _ allPos]
  simp only [Fraction.ratProduct,Rat.mul_one]
  apply Rat.not_le.mp
  intro back
  apply Rat.not_le.mpr below
  apply Rat.le_trans back
  apply Rat.mul_le_mul_of_nonneg_left _ (WitegRecordedBlock.nonnegative ..)
  apply Rat.mul_le_mul_of_nonneg_left _ (WitegRecordedBlock.nonnegative ..)
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right up (WitegRecordedBlock.nonnegative ..))
  exact Rat.mul_le_mul_of_nonneg_left (horizon_value _ hL _ _) (Rat.le_trans (WitegRecordedBlock.nonnegative ..) up)

#print axioms table_bound
#print axioms prune
end WitegTerminalTable
