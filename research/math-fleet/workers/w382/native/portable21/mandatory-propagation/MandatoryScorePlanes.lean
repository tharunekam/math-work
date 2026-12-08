import PhysicalScorePages
import WindowPlanes
import MandatoryCapacity

namespace Erdos142Interval90.MandatoryScorePlanes
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.TruthColumns Erdos142Interval90.WindowPlanes
open Erdos142Interval90.PhysicalScore Erdos142Interval90.MandatoryCapacity

private def planes (p : Digits) := [p.one,p.two,p.four,p.eight]

private theorem planes_at (p : Digits) (i : Nat) : value i (planes p) = read p i := by
  simp [planes,value,read]

private theorem shifted (xs : List Nat) (w step : Nat) (room : step ≤ w) :
    value w (xs.map (fun x=>x<<<step)) = value (w-step) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [value,Nat.testBit_shiftLeft,room,ih]

/-- Compute the full strict derivative. The comparator is valid even for a nonmonotone candidate table. -/
def derivative (width j : Nat) (p : Digits) :=
  column width j &&& leBits ((planes p).map (fun x=>x<<<2^j)) (planes p) 0

theorem derivative_at (width j w : Nat) (p : Digits) (site : j<width) (within : w<2^width) :
    (derivative width j p).testBit w = true ↔
      w.testBit j = true ∧ read p (w-2^j) < read p w := by
  simp only [derivative,Nat.testBit_and,Bool.and_eq_true,column_get width j w site within,
    leBits_at,Nat.zero_testBit,Bool.false_eq_true,if_false,planes_at]
  constructor
  · rintro ⟨on,less⟩
    rw [shifted _ _ _ (Nat.ge_two_pow_of_testBit on),planes_at] at less
    exact ⟨on,by omega⟩
  · rintro ⟨on,less⟩
    refine ⟨on,?_⟩
    rw [shifted _ _ _ (Nat.ge_two_pow_of_testBit on),planes_at]
    omega

private theorem mask_word (n w : Nat) (within : w < 2^n) : mask w.testBit 0 n=w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i<n
  · simp only [mask_testBit _ _ _ _ inside,Nat.zero_add]
  · have grow : 2^n≤2^i := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask_bounded _ _ _) grow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le within grow)]

theorem clear_eq (n w j : Nat) (within : w<2^n) (site : j<n) (set : w.testBit j=true) :
    clear n w j=w-2^j := by
  have small : clear n w j < 2^n := Nat.lt_of_le_of_lt Nat.and_le_left within
  have raised := SupersetPlanes.mask_insert (clear n w j).testBit w.testBit 0 n j site
    (fun i hi different => by
      have ne : j≠i := Ne.symm different
      simp [clear,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_of_ne ne,
        Nat.testBit_two_pow_sub_one,hi])
    (by simp [clear,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,site])
    (by simpa using set)
  rw [mask_word _ _ small,mask_word _ _ within] at raised
  omega

private theorem raw (w : Nat) (within : w < 2^23) : cap23 w=read (build 23 14) w := by
  have q : w/1024 < 2^13 := by
    change w/1024 < 8192
    change w < 8388608 at within
    omega
  have row := pages_at 13 (build 23 14) (w/1024) (w%1024) q (Nat.mod_lt _ (by decide))
  have total : 1024*(w/1024)+w%1024=w := Nat.div_add_mod _ _
  simpa only [cap23,bank23,total] using row

theorem certified_site (s : Nat → Bool) (w j : Nat) (site : j<23) (within : w<2^23)
    (free : Free s 23) (support : ∀ i<23,s i=true → w.testBit i=true)
    (saturated : count s 0 23=cap23 w)
    (mark : (derivative 23 j (build 23 14)).testBit w=true) : s j=true := by
  obtain ⟨set,drop⟩ := (derivative_at 23 j w _ site within).mp mark
  have earlier : w-2^j < 2^23 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) within
  apply required cap23_upper within free support saturated
  rw [clear_eq 23 w j within site set,raw _ earlier,raw _ within]
  exact drop

#print axioms certified_site
end Erdos142Interval90.MandatoryScorePlanes
