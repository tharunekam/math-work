import ExtensionAnchors
import Mathlib.Tactic

namespace Erdos132.FieldSpoke.Special5434
open Erdos132.PlanarGram (Plane sqDist gramPolynomial gram_eq_zero)

abbrev Old (s x : ℝ) : Prop := x=s ∨ x=3*s ∨ x=4*s ∨ x=9*s

/-- The distances to three consecutive equally spaced line sites have
constant second difference at every point of the Euclidean plane. -/
theorem second_difference (a b c p : Plane) {s : ℝ} (positive : 0<s)
    (ab : sqDist a b=s) (ac : sqDist a c=4*s) (bc : sqDist b c=s) :
    sqDist a p-2*sqDist b p+sqDist c p=2*s := by
  have h := gram_eq_zero a b c p
  rw [ab,ac,bc] at h
  have zero : (-2*s)*(sqDist a p-2*sqDist b p+sqDist c p-2*s)^2=0 := by
    unfold gramPolynomial at h
    dsimp only at h
    linear_combination h
  have sq := (mul_eq_zero.mp zero).resolve_left (by linarith)
  have e : sqDist a p-2*sqDist b p+sqDist c p-2*s=0 := by
    by_contra ne
    exact (pow_ne_zero 2 ne) sq
  linarith only [e]

set_option maxHeartbeats 4000000 in
theorem four_old_ranges {s x y z w : ℝ} (positive : 0<s)
    (hx : Old s x) (hy : Old s y) (hz : Old s z) (hw : Old s w)
    (first : x-2*y+z=2*s) (last : y-2*z+w=2*s) :
    x=3*s ∧ y=s ∧ z=s ∧ w=3*s := by
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
    rcases hz with rfl|rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl|rfl <;>
    (repeat' constructor) <;> linarith

/-- Applies to the sole uncovered omission (2,3) in the 159 field tables.
The four old spokes to sites (0,4,5,1) already force a collision with a core
point. No diameter bound on either omitted spoke is necessary. -/
theorem no_exterior (a b c d u v p : Plane) {s : ℝ} (positive : 0<s)
    (ab : sqDist a b=s) (ac : sqDist a c=4*s) (bc : sqDist b c=s)
    (bd : sqDist b d=4*s) (cd : sqDist c d=s)
    (au : sqDist a u=3*s) (av : sqDist a v=3*s)
    (du : sqDist d u=3*s) (dv : sqDist d v=3*s)
    (ends : a≠d) (uv : u≠v) (up : u≠p) (vp : v≠p)
    (pa : Old s (sqDist a p)) (pb : Old s (sqDist b p))
    (pc : Old s (sqDist c p)) (pd : Old s (sqDist d p)) : False := by
  obtain ⟨ha,_,_,hd⟩ := four_old_ranges positive pa pb pc pd
    (second_difference a b c p positive ab ac bc)
    (second_difference b c d p positive bc bd cd)
  have det := ExtensionAnchors.equal_radii a u v p uv up vp (au.trans av.symm) (au.trans ha.symm)
  apply ends
  calc
    a = _ := ExtensionAnchors.reconstruct_actual _ _ _ _ det
    _ = ExtensionAnchors.reconstruct u v p (sqDist d u) (sqDist d v) (sqDist d p) := by
      rw [au,av,ha,du,dv,hd]
    _ = d := (ExtensionAnchors.reconstruct_actual _ _ _ _ det).symm

end Erdos132.FieldSpoke.Special5434
#print axioms Erdos132.FieldSpoke.Special5434.second_difference
#print axioms Erdos132.FieldSpoke.Special5434.four_old_ranges
#print axioms Erdos132.FieldSpoke.Special5434.no_exterior
