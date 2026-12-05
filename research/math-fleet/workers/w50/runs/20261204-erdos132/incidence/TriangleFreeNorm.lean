import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos132.TriangleFreeNorm

variable {k : Type*} [Field k]

def norm (c : k →+* k) (z : k) := z*c z

theorem norm_div (c : k →+* k) (x y : k) : norm c (x/y) = norm c x / norm c y := by
  simp only [norm,map_div₀,div_mul_div_comm]

theorem norm_neg (c : k →+* k) (x : k) : norm c (-x) = norm c x := by
  simp [norm]

/-- An equilateral triangle for a nonzero norm value would give a nontrivial
cube root on which c acts by inversion. This is impossible if c fixes the
cube roots of unity and 3 is nonzero. -/
theorem no_unit_triangle (c : k →+* k) (three : (3 : k) ≠ 0)
    (fixes : ∀ t : k, t^3=1 → c t=t) (r : k)
    (unit : norm c r = 1) (other : norm c (1-r) = 1) : False := by
  change r*c r = 1 at unit
  change (1-r)*c (1-r) = 1 at other
  rw [map_sub,map_one] at other
  have tr : r+c r = 1 := by linear_combination unit - other
  have poly : r^2-r+1 = 0 := by linear_combination r * tr - unit
  have cube : (-r)^3=1 := by linear_combination -(r+1) * poly
  have square : (-r)*(-r) = 1 := by
    calc
      _ = (-r)*c (-r) := by rw [fixes _ cube]
      _ = 1 := by simpa using unit
  have neg : -r = 1 := by simpa only [pow_succ,pow_zero,one_mul,square] using cube
  have eq : r = -1 := by simpa using congrArg Neg.neg neg
  rw [eq] at poly
  exact three (by linear_combination poly)

/-- The graph of every nonzero residue norm is triangle-free. -/
theorem no_norm_triangle (c : k →+* k) (three : (3 : k) ≠ 0)
    (fixes : ∀ t : k, t^3=1 → c t=t) (D : k) (nz : D ≠ 0)
    (a b e : k) (ab : norm c (b-a)=D) (be : norm c (e-b)=D)
    (ae : norm c (e-a)=D) : False := by
  have ba : b-a ≠ 0 := by
    intro h
    exact nz (by simpa [h,norm] using ab.symm)
  let r := (e-a)/(b-a)
  apply no_unit_triangle c three fixes r
  · dsimp only [r]
    rw [norm_div,ae,ab,div_self nz]
  · have sub : 1-r=(b-e)/(b-a) := by
      dsimp only [r]
      field_simp [ba]
      ring
    rw [sub,norm_div]
    have eb : norm c (b-e)=D := by
      rw [←neg_sub e b,norm_neg,be]
    rw [eb,ab,div_self nz]

/-- In particular, any Frobenius with exponent 3m+1 fixes all cube roots.
The size or degree of the ambient extension plays no role here. -/
theorem frobenius_fixes_cube (c : k →+* k) (m : ℕ)
    (frob : ∀ t : k, c t=t^(3*m+1)) (t : k) (ht : t^3=1) : c t=t := by
  rw [frob,pow_succ,pow_mul,ht,one_pow,one_mul]

end Erdos132.TriangleFreeNorm

#print axioms Erdos132.TriangleFreeNorm.no_norm_triangle
#print axioms Erdos132.TriangleFreeNorm.frobenius_fixes_cube
