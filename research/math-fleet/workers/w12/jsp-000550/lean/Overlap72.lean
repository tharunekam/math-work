import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
/-! The finite intersections, Chinese remainder implication, and polynomial identity.
The arithmetic inputs from the Jacobians and number fields are separately verified. -/
set_option exponentiation.threshold 2048
namespace JSP000550.Overlap72
def row37 : Nat := 0x3f00703803f0380380381f80381c01f81c01c01c0fc01c0e00fc0e00e00e07e00e07007e0700700703f00703803f0380380381f80381c01f81c01c01c0fc01c0e00fc0e00e00e07e00e07007e0700700703f00703803f0380380381f80381c01f81c01c01c0fc01c0e00fc0e00e00e07e00e07007e0700700703f00703803f0380380381f80381c01f81c01c01c0fc01c0e00fc0e00e00e07e00e07007e07007007
def row53 : Nat := 0x1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f
def row59 : Nat := 0x46444c46246446226246232226231232231131231191131189191188989188c88988c48c88c44c48c46444c46246446226246232226231232231131231191131189191188989188c88988c48c88c44c48c46444c46246446226246232226231232231131231191131189191188989188c88988c48c88c44c48c46444c46246446226246232226231232231131231191131189191188989188c88988c48c88c44c48c
def row83 : Nat := 0x1c01f8007e00e38038038e00fc003f0071c01c01c7007e001f8038e00e00e3803f000fc01c70070071c01f8007e00e38038038e00fc003f0071c01c01c7007e001f8038e00e00e3803f000fc01c70070071c01f8007e00e38038038e00fc003f0071c01c01c7007e001f8038e00e00e3803f000fc01c70070071c01f8007e00e38038038e00fc003f0071c01c01c7007e001f8038e00e00e3803f000fc01c7007007
def row823 : Nat := 0x46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c
def row1223 : Nat := 0x7abd5ebabd5eaebd5eaf3d5eaf5d5eaf575eaf579eaf57aeaf57abaf57abcf57abd757abd5d7abd5e7abd5ebabd5eaebd5eaf3d5eaf5d5eaf575eaf579eaf57aeaf57abaf57abcf57abd757abd5d7abd5e7abd5ebabd5eaebd5eaf3d5eaf5d5eaf575eaf579eaf57aeaf57abaf57abcf57abd757abd5d7abd5e7abd5ebabd5eaebd5eaf3d5eaf5d5eaf575eaf579eaf57aeaf57abaf57abcf57abd757abd5d7abd5e
def accepted : List (List Nat) := [[2, 0, 1, 6], [2, 0, 1, 14], [2, 0, 9, 6], [2, 0, 9, 14], [2, 8, 1, 6], [2, 8, 1, 14], [2, 8, 9, 6], [2, 8, 9, 14], [10, 0, 1, 6], [10, 0, 1, 14], [10, 0, 9, 6], [10, 0, 9, 14], [10, 8, 1, 6], [10, 8, 1, 14], [10, 8, 9, 6], [10, 8, 9, 14]]
theorem all_two_residues : accepted.all (fun v => v.map (· % 8) == [2,0,1,6]) = true := by decide
def joined : Nat := row37 &&& row53 &&& row59 &&& row83 &&& row823 &&& row1223
theorem exact_join : joined = 2 ^ 2 + 2 ^ 83 + 2 ^ 164 + 2 ^ 245 + 2 ^ 326 + 2 ^ 407 + 2 ^ 488 + 2 ^ 569 + 2 ^ 650 + 2 ^ 731 + 2 ^ 812 + 2 ^ 893 + 2 ^ 974 + 2 ^ 1055 + 2 ^ 1136 + 2 ^ 1217 := by decide
theorem lift_congruences {a b : ℤ} (h₈ : a ≡ b [ZMOD 8]) (h₉ : a ≡ b [ZMOD 9]) :
    a ≡ b [ZMOD 72] := (Int.modEq_and_modEq_iff_modEq_mul (m := 8) (n := 9) (by decide)).mp ⟨h₈,h₉⟩
theorem overlap_identity {R : Type*} [CommRing R] (t : R) :
    9*(9*t^6+32*t^5-100*t^3+32*t+36) - (9*t^3+16*t^2-22*t-2)^2 =
    20*(t-2)*(t+1)^2*(7*t-8) := by ring
theorem difference_in_multiple {A : Type*} [AddCommGroup A] (x y z w : A) (m n a b : ℤ) :
    (72*m+2) • x + (72*n) • y + (72*a+1) • z + (72*b-2) • w -
       ((2:ℤ) • x + z - (2:ℤ) • w) =
      (72:ℤ) • (m • x + n • y + a • z + b • w) := by
  simp only [zsmul_add, mul_zsmul, add_zsmul, sub_zsmul, one_zsmul]
  abel
#print axioms all_two_residues
#print axioms exact_join
#print axioms lift_congruences
#print axioms overlap_identity
#print axioms difference_in_multiple
end JSP000550.Overlap72
