import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

namespace Erdos132.ResiduePhaseGrid

/-- Cancel the difference of two norm-one phases in a mixed squared norm.
Uppercase letters stand for the corresponding conjugates. -/
theorem mixed_phase_identity {R : Type*} [CommRing R] [IsDomain R]
    (z Z w W a A b B : R) (ha : a*A=1) (hb : b*B=1) (different : a≠b)
    (same : (z+a*w)*(Z+A*W)=(z+b*w)*(Z+B*W)) :
    a*b*(Z*w)=z*W := by
  have clear (u U : R) (unit : u*U=1) :
      u*((z+u*w)*(Z+U*W))=(z+u*w)*(u*Z+W) := by
    calc
      _ = (z+u*w)*(u*Z+(u*U)*W) := by ring
      _ = _ := by rw [unit,one_mul]
  have zero : (a-b)*(a*b*(Z*w)-z*W)=0 := by
    calc
      _ = b*((z+a*w)*(a*Z+W))-a*((z+b*w)*(b*Z+W)) := by ring
      _ = 0 := by rw [←clear a A ha,←clear b B hb,same]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr different))

/-- In the residue field, transverse directions distinguish all norm-one
phases reducing to one. Applied to fifth roots of unity in residue
characteristic five, three different phases give three physical lengths. -/
theorem transverse_norms_ne {R k : Type*} [CommRing R] [IsDomain R] [CommRing k]
    (res : R →+* k) (z Z w W a A b B : R)
    (ha : a*A=1) (hb : b*B=1) (different : a≠b)
    (first : res a=1) (second : res b=1)
    (transverse : res Z*res w≠res z*res W) :
    (z+a*w)*(Z+A*W) ≠ (z+b*w)*(Z+B*W) := by
  intro same
  have measured := congrArg res (mixed_phase_identity z Z w W a A b B ha hb different same)
  apply transverse
  simpa only [map_mul,first,second,one_mul] using measured

end Erdos132.ResiduePhaseGrid

#print axioms Erdos132.ResiduePhaseGrid.mixed_phase_identity
#print axioms Erdos132.ResiduePhaseGrid.transverse_norms_ne
