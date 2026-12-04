from pathlib import Path
import json
P=Path(__file__).resolve().parent;r=json.loads((P/'verified.json').read_text());k=json.loads((P/'centers.json').read_text())
print("""import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
set_option exponentiation.threshold 2048
namespace JSP000550.Center216
""")
for p,mask in r['rows']:print(f'def row{p} : Nat := {mask}')
print('theorem exact_finite_join : ('+' &&& '.join('row'+str(p)for p,v in r['rows'])+') = '+' + '.join('2^'+str(81*j+2)for j in range(16))+' := by decide')
print("""theorem lift216 {a b : ℤ} (h : a ≡ b [ZMOD 8]) (k : a ≡ b [ZMOD 27]) :
    a ≡ b [ZMOD 216] :=
  (Int.modEq_and_modEq_iff_modEq_mul (m:=8) (n:=27) (by decide)).mp ⟨h,k⟩
def F {R : Type*} [CommRing R] (t : R) : R := t*(t^2-1)*(t^2-4)
theorem overlap_factor {R : Type*} [CommRing R] (h : R) :
    F (8*h) - 2*F (7*h) = -6*h*(h^2-1)*(141*h^2-4) := by unfold F; ring
""")
mods=[32,243]+k['ordinary_primes_forced_to_overlap_direction'];prod=1
print('theorem center_congruence {x y : ℤ}')
for i,m in enumerate(mods):print(f'    (h{i} : 7*y ≡ 8*x [ZMOD {m}])')
print(f"    : 7*y ≡ 8*x [ZMOD {k['divisor_of_7y_minus_8x']}] := by")
prod=mods[0];hf='h0'
for i,m in enumerate(mods[1:],1):
 print(f'  have a{i} : 7*y ≡ 8*x [ZMOD {prod*m}] := (Int.modEq_and_modEq_iff_modEq_mul (m:={prod}) (n:={m}) (by decide)).mp ⟨{hf},h{i}⟩')
 hf=f'a{i}';prod*=m
print('  exact '+hf)
print('#print axioms exact_finite_join\n#print axioms lift216\n#print axioms overlap_factor\n#print axioms center_congruence\nend JSP000550.Center216')
