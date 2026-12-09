-- Concrete Eq.refl inputs for Mathlib.Tactic.NormNum.Prime at 0df444a360e.
-- This file checks the arithmetic inputs to the plugin's proof construction.
namespace NormNumPrimeInputs
theorem input3_lower : Nat.ble 2 3 = true := Eq.refl true
#print axioms input3_lower
theorem input3_odd : 1 = 3 % (2 : Nat) := Eq.refl 1
#print axioms input3_odd
theorem input3_stop3 : Nat.ble (3 * 3) 3 = false := Eq.refl false
#print axioms input3_stop3
theorem input5_lower : Nat.ble 2 5 = true := Eq.refl true
#print axioms input5_lower
theorem input5_odd : 1 = 5 % (2 : Nat) := Eq.refl 1
#print axioms input5_odd
theorem input5_stop3 : Nat.ble (3 * 3) 5 = false := Eq.refl false
#print axioms input5_stop3
theorem input7_lower : Nat.ble 2 7 = true := Eq.refl true
#print axioms input7_lower
theorem input7_odd : 1 = 7 % (2 : Nat) := Eq.refl 1
#print axioms input7_odd
theorem input7_stop3 : Nat.ble (3 * 3) 7 = false := Eq.refl false
#print axioms input7_stop3
theorem input19_lower : Nat.ble 2 19 = true := Eq.refl true
#print axioms input19_lower
theorem input19_odd : 1 = 19 % (2 : Nat) := Eq.refl 1
#print axioms input19_odd
theorem input19_advance3 : (3 : Nat) + 2 = 5 := Eq.refl 5
#print axioms input19_advance3
theorem input19_remainder3 : Nat.beq (19 % 3) 0 = false := Eq.refl false
#print axioms input19_remainder3
theorem input19_stop5 : Nat.ble (5 * 5) 19 = false := Eq.refl false
#print axioms input19_stop5
theorem input31_lower : Nat.ble 2 31 = true := Eq.refl true
#print axioms input31_lower
theorem input31_odd : 1 = 31 % (2 : Nat) := Eq.refl 1
#print axioms input31_odd
theorem input31_advance3 : (3 : Nat) + 2 = 5 := Eq.refl 5
#print axioms input31_advance3
theorem input31_remainder3 : Nat.beq (31 % 3) 0 = false := Eq.refl false
#print axioms input31_remainder3
theorem input31_advance5 : (5 : Nat) + 2 = 7 := Eq.refl 7
#print axioms input31_advance5
theorem input31_remainder5 : Nat.beq (31 % 5) 0 = false := Eq.refl false
#print axioms input31_remainder5
theorem input31_stop7 : Nat.ble (7 * 7) 31 = false := Eq.refl false
#print axioms input31_stop7
theorem input223_lower : Nat.ble 2 223 = true := Eq.refl true
#print axioms input223_lower
theorem input223_odd : 1 = 223 % (2 : Nat) := Eq.refl 1
#print axioms input223_odd
theorem input223_advance3 : (3 : Nat) + 2 = 5 := Eq.refl 5
#print axioms input223_advance3
theorem input223_remainder3 : Nat.beq (223 % 3) 0 = false := Eq.refl false
#print axioms input223_remainder3
theorem input223_advance5 : (5 : Nat) + 2 = 7 := Eq.refl 7
#print axioms input223_advance5
theorem input223_remainder5 : Nat.beq (223 % 5) 0 = false := Eq.refl false
#print axioms input223_remainder5
theorem input223_advance7 : (7 : Nat) + 2 = 9 := Eq.refl 9
#print axioms input223_advance7
theorem input223_remainder7 : Nat.beq (223 % 7) 0 = false := Eq.refl false
#print axioms input223_remainder7
theorem input223_advance9 : (9 : Nat) + 2 = 11 := Eq.refl 11
#print axioms input223_advance9
theorem input223_composite9 : (3 : Nat) * 3 = 9 := Eq.refl 9
#print axioms input223_composite9
theorem input223_divisor9 : Nat.ble 3 1 = false := Eq.refl false
#print axioms input223_divisor9
theorem input223_quotient9 : Nat.ble 3 1 = false := Eq.refl false
#print axioms input223_quotient9
theorem input223_advance11 : (11 : Nat) + 2 = 13 := Eq.refl 13
#print axioms input223_advance11
theorem input223_remainder11 : Nat.beq (223 % 11) 0 = false := Eq.refl false
#print axioms input223_remainder11
theorem input223_advance13 : (13 : Nat) + 2 = 15 := Eq.refl 15
#print axioms input223_advance13
theorem input223_remainder13 : Nat.beq (223 % 13) 0 = false := Eq.refl false
#print axioms input223_remainder13
theorem input223_stop15 : Nat.ble (15 * 15) 223 = false := Eq.refl false
#print axioms input223_stop15
theorem input607_lower : Nat.ble 2 607 = true := Eq.refl true
#print axioms input607_lower
theorem input607_odd : 1 = 607 % (2 : Nat) := Eq.refl 1
#print axioms input607_odd
theorem input607_advance3 : (3 : Nat) + 2 = 5 := Eq.refl 5
#print axioms input607_advance3
theorem input607_remainder3 : Nat.beq (607 % 3) 0 = false := Eq.refl false
#print axioms input607_remainder3
theorem input607_advance5 : (5 : Nat) + 2 = 7 := Eq.refl 7
#print axioms input607_advance5
theorem input607_remainder5 : Nat.beq (607 % 5) 0 = false := Eq.refl false
#print axioms input607_remainder5
theorem input607_advance7 : (7 : Nat) + 2 = 9 := Eq.refl 9
#print axioms input607_advance7
theorem input607_remainder7 : Nat.beq (607 % 7) 0 = false := Eq.refl false
#print axioms input607_remainder7
theorem input607_advance9 : (9 : Nat) + 2 = 11 := Eq.refl 11
#print axioms input607_advance9
theorem input607_composite9 : (3 : Nat) * 3 = 9 := Eq.refl 9
#print axioms input607_composite9
theorem input607_divisor9 : Nat.ble 3 1 = false := Eq.refl false
#print axioms input607_divisor9
theorem input607_quotient9 : Nat.ble 3 1 = false := Eq.refl false
#print axioms input607_quotient9
theorem input607_advance11 : (11 : Nat) + 2 = 13 := Eq.refl 13
#print axioms input607_advance11
theorem input607_remainder11 : Nat.beq (607 % 11) 0 = false := Eq.refl false
#print axioms input607_remainder11
theorem input607_advance13 : (13 : Nat) + 2 = 15 := Eq.refl 15
#print axioms input607_advance13
theorem input607_remainder13 : Nat.beq (607 % 13) 0 = false := Eq.refl false
#print axioms input607_remainder13
theorem input607_advance15 : (15 : Nat) + 2 = 17 := Eq.refl 17
#print axioms input607_advance15
theorem input607_composite15 : (3 : Nat) * 5 = 15 := Eq.refl 15
#print axioms input607_composite15
theorem input607_divisor15 : Nat.ble 3 1 = false := Eq.refl false
#print axioms input607_divisor15
theorem input607_quotient15 : Nat.ble 5 1 = false := Eq.refl false
#print axioms input607_quotient15
theorem input607_advance17 : (17 : Nat) + 2 = 19 := Eq.refl 19
#print axioms input607_advance17
theorem input607_remainder17 : Nat.beq (607 % 17) 0 = false := Eq.refl false
#print axioms input607_remainder17
theorem input607_advance19 : (19 : Nat) + 2 = 21 := Eq.refl 21
#print axioms input607_advance19
theorem input607_remainder19 : Nat.beq (607 % 19) 0 = false := Eq.refl false
#print axioms input607_remainder19
theorem input607_advance21 : (21 : Nat) + 2 = 23 := Eq.refl 23
#print axioms input607_advance21
theorem input607_composite21 : (3 : Nat) * 7 = 21 := Eq.refl 21
#print axioms input607_composite21
theorem input607_divisor21 : Nat.ble 3 1 = false := Eq.refl false
#print axioms input607_divisor21
theorem input607_quotient21 : Nat.ble 7 1 = false := Eq.refl false
#print axioms input607_quotient21
theorem input607_advance23 : (23 : Nat) + 2 = 25 := Eq.refl 25
#print axioms input607_advance23
theorem input607_remainder23 : Nat.beq (607 % 23) 0 = false := Eq.refl false
#print axioms input607_remainder23
theorem input607_stop25 : Nat.ble (25 * 25) 607 = false := Eq.refl false
#print axioms input607_stop25
theorem tag31_bounds : 31 ≤ (31 : Nat) ∧ 31 ≤ (607 : Nat) := ⟨by decide, by decide⟩
#print axioms tag31_bounds
theorem tag223_bounds : 31 ≤ (223 : Nat) ∧ 223 ≤ (607 : Nat) := ⟨by decide, by decide⟩
#print axioms tag223_bounds
theorem tag607_bounds : 31 ≤ (607 : Nat) ∧ 607 ≤ (607 : Nat) := ⟨by decide, by decide⟩
#print axioms tag607_bounds
end NormNumPrimeInputs
