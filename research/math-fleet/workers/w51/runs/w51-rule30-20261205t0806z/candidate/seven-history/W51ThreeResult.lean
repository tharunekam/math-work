import W51ThreeBank0
import W51ThreeBank1
import W51ThreeBank2
import W51ThreeBank3
import W51ThreeBank4
import W51ThreeBank5
import W51ThreeBank6
import W51ThreeBank7
import W51ThreeCalibration
import W51ThreeDeadline

/-! The computed pages discharge the finite hypotheses of the physical
classification and the exact all-column deadline. -/

namespace W51.ThreeResult

open W51.ThreeWitness W51.ThreePhysical W51.Word13

private theorem all_pages (k : Nat) (hk : k<64) : Page k := by
  match k with
  | 0 => exact W51.ThreeWitness.Calibration.first
  | 1 => exact W51.ThreeWitness.Bank0.page1
  | 2 => exact W51.ThreeWitness.Bank0.page2
  | 3 => exact W51.ThreeWitness.Bank0.page3
  | 4 => exact W51.ThreeWitness.Bank0.page4
  | 5 => exact W51.ThreeWitness.Bank0.page5
  | 6 => exact W51.ThreeWitness.Bank0.page6
  | 7 => exact W51.ThreeWitness.Bank0.page7
  | 8 => exact W51.ThreeWitness.Bank1.page8
  | 9 => exact W51.ThreeWitness.Bank1.page9
  | 10 => exact W51.ThreeWitness.Bank1.page10
  | 11 => exact W51.ThreeWitness.Bank1.page11
  | 12 => exact W51.ThreeWitness.Bank1.page12
  | 13 => exact W51.ThreeWitness.Bank1.page13
  | 14 => exact W51.ThreeWitness.Bank1.page14
  | 15 => exact W51.ThreeWitness.Bank1.page15
  | 16 => exact W51.ThreeWitness.Bank2.page16
  | 17 => exact W51.ThreeWitness.Bank2.page17
  | 18 => exact W51.ThreeWitness.Bank2.page18
  | 19 => exact W51.ThreeWitness.Bank2.page19
  | 20 => exact W51.ThreeWitness.Bank2.page20
  | 21 => exact W51.ThreeWitness.Bank2.page21
  | 22 => exact W51.ThreeWitness.Bank2.page22
  | 23 => exact W51.ThreeWitness.Bank2.page23
  | 24 => exact W51.ThreeWitness.Bank3.page24
  | 25 => exact W51.ThreeWitness.Bank3.page25
  | 26 => exact W51.ThreeWitness.Bank3.page26
  | 27 => exact W51.ThreeWitness.Bank3.page27
  | 28 => exact W51.ThreeWitness.Bank3.page28
  | 29 => exact W51.ThreeWitness.Bank3.page29
  | 30 => exact W51.ThreeWitness.Bank3.page30
  | 31 => exact W51.ThreeWitness.Bank3.page31
  | 32 => exact W51.ThreeWitness.Calibration.middle
  | 33 => exact W51.ThreeWitness.Bank4.page33
  | 34 => exact W51.ThreeWitness.Bank4.page34
  | 35 => exact W51.ThreeWitness.Bank4.page35
  | 36 => exact W51.ThreeWitness.Bank4.page36
  | 37 => exact W51.ThreeWitness.Bank4.page37
  | 38 => exact W51.ThreeWitness.Bank4.page38
  | 39 => exact W51.ThreeWitness.Bank4.page39
  | 40 => exact W51.ThreeWitness.Bank5.page40
  | 41 => exact W51.ThreeWitness.Bank5.page41
  | 42 => exact W51.ThreeWitness.Bank5.page42
  | 43 => exact W51.ThreeWitness.Bank5.page43
  | 44 => exact W51.ThreeWitness.Bank5.page44
  | 45 => exact W51.ThreeWitness.Bank5.page45
  | 46 => exact W51.ThreeWitness.Bank5.page46
  | 47 => exact W51.ThreeWitness.Bank5.page47
  | 48 => exact W51.ThreeWitness.Bank6.page48
  | 49 => exact W51.ThreeWitness.Bank6.page49
  | 50 => exact W51.ThreeWitness.Bank6.page50
  | 51 => exact W51.ThreeWitness.Bank6.page51
  | 52 => exact W51.ThreeWitness.Bank6.page52
  | 53 => exact W51.ThreeWitness.Bank6.page53
  | 54 => exact W51.ThreeWitness.Bank6.page54
  | 55 => exact W51.ThreeWitness.Bank6.page55
  | 56 => exact W51.ThreeWitness.Bank7.page56
  | 57 => exact W51.ThreeWitness.Bank7.page57
  | 58 => exact W51.ThreeWitness.Bank7.page58
  | 59 => exact W51.ThreeWitness.Bank7.page59
  | 60 => exact W51.ThreeWitness.Bank7.page60
  | 61 => exact W51.ThreeWitness.Bank7.page61
  | 62 => exact W51.ThreeWitness.Bank7.page62
  | 63 => exact W51.ThreeWitness.Calibration.last
  | n+64 => omega

/-- The first age by which every nonforcing fourteen-letter history has
two distinct eastern triples, at any spatial columns in the singleton. -/
theorem least_deadline (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0)) (update : Evolves s)
    (T : Nat) : CompleteAt s T ↔ 3934≤T :=
  W51.ThreeDeadline.sharp s start update all_pages T

/-- The two universal forcing words of length fourteen, as a complete
singleton classification inside the smallest sufficient time window. -/
theorem exactly_fourteen (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0)) (update : Evolves s)
    (w : Nat) (hw : w<16384) :
    (∃ z, ∀ A c, A+14≤3934 → History s w A c → read s (A+14) c=z) ↔ w=12 ∨ w=8204 :=
  classification s start update all_pages w hw

/-- Any shorter chronological word occurs with two distinct subsequent
eastern triples in the singleton by the same deadline. -/
theorem no_shorter (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0)) (update : Evolves s)
    (n w : Nat) (hn : n<14) (hw : w<2^n) :
    ∃ (A B : Nat) (c d : Int), A+n≤3934 ∧ B+n≤3934 ∧
      (∀ j, j<n → s (A+j) c=w.testBit j) ∧ (∀ j, j<n → s (B+j) d=w.testBit j) ∧
      read s (A+n) c≠read s (B+n) d := by
  let k := 14-n
  let v := 2^k*w+1
  have hk : 0<k := by dsimp [k]; omega
  have wide : 2≤2^k := Nat.pow_le_pow_right Nat.zero_lt_two (show 1≤k by omega)
  have small : v<16384 := calc
    v < 2^k*(w+1) := by dsimp [v]; rw [Nat.mul_succ]; omega
    _ ≤ 2^k*2^n := Nat.mul_le_mul_left _ (by omega)
    _ = 2^(k+n) := (Nat.pow_add 2 k n).symm
    _ = 2^14 := congrArg (fun e : Nat => (2 : Nat)^e) (by dsimp [k]; omega)
    _ = 16384 := by decide
  have first : v.testBit 0=true := by
    change (2^k*w+1).testBit 0=true
    simp only [Nat.testBit_two_pow_mul_add w (show 1<2^k by omega) 0,if_pos hk] <;> decide
  have n0 : v≠12 := fun e => (by decide : (12 : Nat).testBit 0≠true) (e ▸ first)
  have n1 : v≠8204 := fun e => (by decide : (8204 : Nat).testBit 0≠true) (e ▸ first)
  have suffix (a : Nat) (c : Int) (h : History s v a c) (j : Nat) (hj : j<n) :
      s (a+k+j) c=w.testBit j := by
    have word := h (k+j) (by dsimp [k]; omega)
    rw [show a+k+j=a+(k+j) by omega,word]
    change (2^k*w+1).testBit (k+j)=_
    rw [Nat.testBit_two_pow_mul_add w (show 1<2^k by omega),if_neg (by omega),
      show k+j-k=j by omega]
  obtain ⟨a,b,c,d,ha,hb,wa,wb,ne⟩ := coverage s start update all_pages 3934 (by decide) v small n0 n1
  have shift (a : Nat) : a+k+n=a+14 := by dsimp [k]; omega
  exact ⟨a+k,b+k,c,d,by rw [shift]; exact ha,by rw [shift]; exact hb,
    suffix a c wa,suffix b d wb,by rw [shift,shift]; exact ne⟩

#print axioms no_shorter
#print axioms least_deadline
#print axioms exactly_fourteen
end W51.ThreeResult
