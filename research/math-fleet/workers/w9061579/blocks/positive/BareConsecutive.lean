prelude
import Init.Prelude

namespace A087597.BarePrefix

noncomputable def triangle (n : Nat) : Nat :=
  Nat.div (Nat.mul n (Nat.succ n)) 2

noncomputable def hasIndexBelow (n z : Nat) : Bool :=
  Nat.rec false (fun i seen => Bool.or seen (Nat.beq (triangle i) z)) n

noncomputable def isThreePrefixEnd (k : Nat) : Bool :=
  let z := triangle k
  Bool.and (Nat.ble 100 z) (Bool.and (Nat.ble z 13699)
    (Bool.and (hasIndexBelow 54 (Nat.div z 10))
              (hasIndexBelow 17 (Nat.div z 100))))

noncomputable def expected (k : Nat) : Bool :=
  let z := triangle k
  Bool.or (Nat.beq z 105) (Bool.or (Nat.beq z 153) (Nat.beq z 666))

noncomputable def row (k : Nat) : Bool :=
  Bool.rec (Bool.rec true false (expected k)) (expected k) (isThreePrefixEnd k)

noncomputable def range (start length : Nat) : Bool :=
  Nat.rec true (fun i seen => Bool.and seen (row (Nat.add start i))) length

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem indices_0_9 : Eq (range 0 10) true := Eq.refl true
theorem indices_10_19 : Eq (range 10 10) true := Eq.refl true
theorem indices_20_29 : Eq (range 20 10) true := Eq.refl true
theorem indices_30_39 : Eq (range 30 10) true := Eq.refl true
theorem indices_40_49 : Eq (range 40 10) true := Eq.refl true
theorem indices_50_59 : Eq (range 50 10) true := Eq.refl true
theorem indices_60_69 : Eq (range 60 10) true := Eq.refl true
theorem indices_70_79 : Eq (range 70 10) true := Eq.refl true
theorem indices_80_89 : Eq (range 80 10) true := Eq.refl true
theorem indices_90_99 : Eq (range 90 10) true := Eq.refl true
theorem indices_100_109 : Eq (range 100 10) true := Eq.refl true
theorem indices_110_119 : Eq (range 110 10) true := Eq.refl true
theorem indices_120_129 : Eq (range 120 10) true := Eq.refl true
theorem indices_130_139 : Eq (range 130 10) true := Eq.refl true
theorem indices_140_149 : Eq (range 140 10) true := Eq.refl true
theorem indices_150_159 : Eq (range 150 10) true := Eq.refl true
theorem indices_160_165 : Eq (range 160 6) true := Eq.refl true

noncomputable def gap (x y : Nat) : Nat :=
  Nat.add (Nat.sub x y) (Nat.sub y x)

noncomputable def differences3 (x y z : Nat) : Nat :=
  Nat.add (Nat.mul 10 (gap x y)) (gap y z)

theorem images_105 : Eq (differences3 1 0 5) (triangle 5) := Eq.refl 15
theorem images_153 : Eq (differences3 1 5 3) 42 := Eq.refl 42
theorem middle_15_excluded : Eq (hasIndexBelow 4 (gap 1 5)) false := Eq.refl false
theorem images_666 : Eq (differences3 6 6 6) (triangle 0) := Eq.refl 0

#print axioms indices_0_9
#print axioms indices_10_19
#print axioms indices_20_29
#print axioms indices_30_39
#print axioms indices_40_49
#print axioms indices_50_59
#print axioms indices_60_69
#print axioms indices_70_79
#print axioms indices_80_89
#print axioms indices_90_99
#print axioms indices_100_109
#print axioms indices_110_119
#print axioms indices_120_129
#print axioms indices_130_139
#print axioms indices_140_149
#print axioms indices_150_159
#print axioms indices_160_165
#print axioms images_105
#print axioms images_153
#print axioms middle_15_excluded
#print axioms images_666
end A087597.BarePrefix

