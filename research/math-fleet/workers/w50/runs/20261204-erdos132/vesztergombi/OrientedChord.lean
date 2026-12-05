import RankOneMiddle

namespace Erdos132.OrientedChord

open Erdos132.RankOneInner (Plane)
open Erdos132.RankOneMiddle (det)
open OMA.R_erdos_132_R2 (dist_sq_coords)

private theorem flip (u a b : Plane) : det u a b = -det u b a := by
  unfold det
  ring

/-- The squared chord comparison expressed in the oriented coordinates of
DiametralFlanks. Equality of the two outer radii eliminates the only error
term in the polynomial identity. -/
private theorem shorter {u a b c : Plane} (radii : dist b u=dist c u)
    (orient : 0 < det u b c*(det u a b+det u a c)) : dist a b<dist a c := by
  let X := (b.ofLp 0-u.ofLp 0)+(c.ofLp 0-u.ofLp 0)
  let Y := (b.ofLp 1-u.ofLp 1)+(c.ofLp 1-u.ofLp 1)
  have identity : (dist a c^2-dist a b^2)*(X^2+Y^2)=4*(det u b c*(det u a b+det u a c)) := by
    have norm := congrArg (fun r : ℝ => r^2) radii
    simp only [dist_sq_coords] at norm
    simp only [dist_sq_coords,det]
    dsimp [X,Y]
    linear_combination
      (2*((a.ofLp 0-u.ofLp 0)*((b.ofLp 0-u.ofLp 0)+(c.ofLp 0-u.ofLp 0))+
          (a.ofLp 1-u.ofLp 1)*((b.ofLp 1-u.ofLp 1)+(c.ofLp 1-u.ofLp 1)))-
        (((b.ofLp 0-u.ofLp 0)+(c.ofLp 0-u.ofLp 0))^2+
          ((b.ofLp 1-u.ofLp 1)+(c.ofLp 1-u.ofLp 1))^2))*norm
  have pos : 0 < (dist a c^2-dist a b^2)*(X^2+Y^2) := by
    rw [identity]
    exact mul_pos (by norm_num) orient
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  by_contra! le
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le)
    (add_nonneg (sq_nonneg X) (sq_nonneg Y)))) pos

/-- Three counterclockwise rays within an open semicircle have strictly
shorter consecutive chords than their endpoint chord on the common circle. -/
theorem chords {u a b c : Plane} {d : ℝ}
    (ha : dist a u=d) (hb : dist b u=d) (hc : dist c u=d)
    (hab : 0<det u a b) (hac : 0<det u a c) (hbc : 0<det u b c) :
    dist a b<dist a c ∧ dist b c<dist a c := by
  have reverse : 0 < det u b a*(det u c b+det u c a) := by
    rw [flip u b a,flip u c b,flip u c a]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hab)
      (add_neg (neg_neg_of_pos hbc) (neg_neg_of_pos hac))
  refine ⟨shorter (hb.trans hc.symm) (mul_pos hbc (add_pos hab hac)),?_⟩
  have h := shorter (u:=u) (a:=c) (b:=b) (c:=a) (hb.trans ha.symm) reverse
  simpa only [dist_comm c b,dist_comm c a] using h

end Erdos132.OrientedChord

#print axioms Erdos132.OrientedChord.chords
