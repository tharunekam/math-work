import Mathlib.Algebra.Group.Subgroup.Basic

namespace BealCM.FiveFibre

def powerTorsion (G : Type*) [CommGroup G] (N : ℕ) : Subgroup G where
  carrier := {x | x^N=1}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change x ^ N = 1 at hx
    change y ^ N = 1 at hy
    change (x * y) ^ N = 1
    rw [mul_pow, hx, hy, one_mul]
  inv_mem' {x} hx := by
    change x ^ N = 1 at hx
    change (x⁻¹) ^ N = 1
    rw [inv_pow, hx, inv_one]

def torsionAction {G : Type*} [CommGroup G] (N : ℕ) (T : G→*G) :
    powerTorsion G N→*powerTorsion G N where
  toFun x := ⟨T x.val,by change T x.val ^ N=1; rw [←map_pow,x.property,map_one]⟩
  map_one' := Subtype.ext T.map_one
  map_mul' x y := Subtype.ext (T.map_mul (x : G) (y : G))

namespace LocalizedTorsion

def torsionMap {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (m : ℕ) : powerTorsion G m →* powerTorsion H m where
  toFun x := ⟨f x.val, by
    change f x.val ^ m = 1
    rw [← map_pow, x.property, map_one]⟩
  map_one' := Subtype.ext f.map_one
  map_mul' x y := Subtype.ext (f.map_mul (x : G) (y : G))

#print axioms torsionMap

end LocalizedTorsion

#print axioms powerTorsion
#print axioms torsionAction

end BealCM.FiveFibre
