import LowerBandLedger
import LowerBandShared
import BandRun

set_option maxHeartbeats 150000


/-! Numeric source and target words and the exact physical row/column hole ledger. -/
namespace CapDP.LowerBandChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.InterfaceProjection CapDP.BitTransfer CapDP.PhysicalImage CapDP.SymbolicImage

def seamDigit (s : LowerTransfer.Seam) (r : Nat) : PairDigit :=
  pairBits (decide (r∈s.first)) (decide (r∈s.second))

theorem input_numeric {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r : Nat) (limit : j≤31) :
    (letter h rev j w r).input=(seamDigit (LowerPhysical.state h rev j) r).val := by
  change encode (inputCells F rev j w r)=_
  let d := seamDigit (LowerPhysical.state h rev j) r
  have both := input_horizontal h rev j w r limit
  have same : inputCells F rev j w r=BandRun.inputRows d := by
    ext x
    by_cases small : x<2
    · interval_cases x
      · simpa only [BandRun.inputRows,Finset.mem_filter,Finset.mem_range,
          show 0<2 by decide,true_and,d,seamDigit,pair_low,decide_eq_true_eq] using both.1
      · simpa only [BandRun.inputRows,Finset.mem_filter,Finset.mem_range,
          show 1<2 by decide,true_and,d,seamDigit,pair_high,decide_eq_true_eq] using both.2
    · have no : x∉inputCells F rev j w r := fun hit => small (input_bound F rev j w r x hit)
      simp [BandRun.inputRows,no,small]
  rw [same]
  exact BandRun.encode_input d

theorem output_numeric {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r : Nat) (limit : j+w≤31) :
    (letter h rev j w r).output=(seamDigit (LowerPhysical.state h rev (j+w)) r).val := by
  let v := seamDigit (LowerPhysical.state h rev (j+w)) r
  change ((encode (inputCells F rev j w r) ||| encode (padCells F rev j w r) |||
      encode (BandChart.state (rotatedValid h rev) j w r).now |||
      encode (BandChart.grp (rotatedValid h rev) j w r).first) / 2^w) % 4=v.val
  rw [encoded_row h rev j w r]
  have both := output_horizontal h rev j w r limit
  calc
    (encode (rowCells h rev j w r) / 2^w) % 4 = v.val % 2^2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      change (((encode (rowCells h rev j w r) / 2^w) % 2^2).testBit i) = _
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
      by_cases small : i<2
      · simp only [small,decide_true,Bool.true_and]
        apply bool_ext
        interval_cases i
        · simp only [Nat.zero_add,bit_encode,v,seamDigit,pair_low,decide_eq_true_eq]
          exact both.1
        · simp only [show 1+w=w+1 by omega,bit_encode,v,seamDigit,pair_high,decide_eq_true_eq]
          exact both.2
      · simp [small]
    _=v.val := Nat.mod_eq_of_lt v.isLt

private theorem count_sum (p : Nat → Bool) (n : Nat) :
    ((List.range n).filter p).length=∑ x ∈ Finset.range n, (if p x then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,Finset.sum_range_succ,ih]
    cases e : p n <;> simp [e]

theorem row_holes {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r : Nat)
    (within : j+w≤LowerPhysical.width rev) (row : r<17) :
    (letter h rev j w r).holes = ∑ x ∈ Finset.range w, if r∈LowerPhysical.holeRows F rev (j+x) then 1 else 0 := by
  change ((List.range w).filter (fun x => !(encode (inputCells F rev j w r) ||| encode (padCells F rev j w r) |||
      encode (BandChart.state (rotatedValid h rev) j w r).now |||
      encode (BandChart.grp (rotatedValid h rev) j w r).first).testBit x)).length=_
  rw [encoded_row h rev j w r,count_sum]
  apply Finset.sum_congr rfl
  intro x member
  have atCell := finalized_missing h rev j w r x within row (Finset.mem_range.mp member)
  have bit := bit_encode (rowCells h rev j w r) x
  cases b : (encode (rowCells h rev j w r)).testBit x <;> simp_all

private theorem row_total {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w n r : Nat) :
    ((marks h rev j w n r).map LowerBand.Mark.holes).sum=
      ∑ x ∈ Finset.range n, (letter h rev j w (r+x)).holes := by
  induction n generalizing r with
  | zero => simp [marks]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [marks,List.map_cons,List.sum_cons,ih,Nat.add_zero]
    have same (x : Nat) : r+1+x=r+(x+1) := by omega
    simp only [same,Nat.add_comm (letter h rev j w r).holes]

private theorem column_total (F : Family) (rev : Bool) (j w : Nat) :
    LowerPhysical.coreCost F rev w j=∑ x ∈ Finset.range w, (LowerPhysical.holeRows F rev (j+x)).card := by
  induction w generalizing j with
  | zero => simp [LowerPhysical.coreCost]
  | succ w ih =>
    rw [Finset.sum_range_succ',LowerPhysical.coreCost,ih]
    have same (x : Nat) : j+1+x=j+(x+1) := by omega
    simp only [same,Nat.add_zero,Nat.add_comm (LowerPhysical.holeRows F rev j).card]

theorem exact_cost {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w : Nat)
    (within : j+w≤LowerPhysical.width rev) :
    ((marks h rev j w 17 0).map LowerBand.Mark.holes).sum=LowerPhysical.coreCost F rev w j := by
  rw [row_total,column_total]
  simp only [Nat.zero_add]
  calc
    _ = ∑ r ∈ Finset.range 17, ∑ x ∈ Finset.range w,
        (if r∈LowerPhysical.holeRows F rev (j+x) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro r hit
      exact row_holes h rev j w r within (Finset.mem_range.mp hit)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      classical
      rw [←Finset.sum_filter]
      simp only [Finset.sum_const,smul_eq_mul,mul_one]
      apply congrArg Finset.card
      ext r
      simp only [Finset.mem_filter,Finset.mem_range]
      exact and_iff_right_of_imp (fun hit => Finset.mem_range.mp (Finset.mem_filter.mp hit).1)

end CapDP.LowerBandChart
