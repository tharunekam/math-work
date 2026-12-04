from pathlib import Path
import json
H=Path(__file__).resolve().parent;D=H.parent/'root7-orientation';r=json.loads((D/'independent72.json').read_text());j=json.loads((D/'prime829.json').read_text())
print("""import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
/-! The finite intersections, Chinese remainder implication, and polynomial identity.
The arithmetic inputs from the Jacobians and number fields are separately verified. -/
set_option exponentiation.threshold 2048
namespace JSP000550.Overlap72""")
for p,x,n in r['rows']:print(f'def row{p} : Nat := {x}')
print('def accepted : List (List Nat) := '+str(j['survivors']))
print('theorem all_two_residues : accepted.all (fun v => v.map (· % 8) == [2,0,1,6]) = true := by decide')
print('def joined : Nat := '+' &&& '.join('row'+str(p)for p,x,n in r['rows']))
print('theorem exact_join : joined = '+' + '.join('2 ^ '+str(81*j+2)for j in range(16))+' := by decide')
print("""theorem lift_congruences {a b : ℤ} (h₈ : a ≡ b [ZMOD 8]) (h₉ : a ≡ b [ZMOD 9]) :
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
end JSP000550.Overlap72""")
