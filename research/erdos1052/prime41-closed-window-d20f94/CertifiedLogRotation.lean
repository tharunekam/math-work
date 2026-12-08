import Init.Omega

/-! Finite logarithmic rotation exclusions for the repeated-41 unanchored sectors
of Erdős 1052. The integer cells are the input to this arithmetic theorem. -/

namespace Erdos1052.CertifiedLogRotation

abbrev scale : Int := 1000000000000000000000000000000
abbrev step : Int := 357552004618083693165971307522
abbrev shift : Int := 321928094887362347870319429489
abbrev cap : Int := 86559105706133573143891833

/-- No translate of the rational orbit meets even the widened cap interval. -/
def AvoidsCap (offset v : Int) : Prop :=
  ∀ u : Int, ¬ (-(v+2) ≤ offset + step*v - scale*u ∧
                   offset + step*v - scale*u ≤ cap+1)

private theorem lattice (r v u z : Int) (offset c remnant : Int)
    (hr : r = offset + step*v - scale*u)
    (hz : z = 1186*v - 3317*u+c) (hc : 3317*offset = scale*c+remnant) :
    3317*r = scale*z + remnant - 681816389768473172949526*v := by
  dsimp [step, scale] at *
  omega

private theorem invert (v u z c : Int) (hz : z = 1186*v-3317*u+c) :
    v = 2794*(z-c) - 3317*(999*v-2794*u) := by omega

theorem unshifted_avoids {v : Int} (hv : 1 ≤ v) (ht : v < 1047649) :
    AvoidsCap 0 v := by
  intro u h
  let r := (0:Int)+step*v-scale*u
  let z := 1186*v-3317*u
  have lo : -(v+2) ≤ r := h.1
  have hi : r ≤ cap+1 := h.2
  have iden := lattice r v u z 0 0 0 rfl (by simp [z]) (by decide)
  have inv := invert v u z 0 (by simp [z])
  dsimp only [cap, scale] at hi iden
  have hz : z=0 ∨ z=1 := by omega
  rcases hz with left | right
  · omega
  · have low : 1045566 ≤ v := by omega
    omega

theorem shifted_avoids {v : Int} (hv : 0 ≤ v) (ht : v < 806816) :
    AvoidsCap shift v := by
  intro u h
  let r := shift+step*v-scale*u
  let z := 1186*v-3317*u+1067
  have lo : -(v+2) ≤ r := h.1
  have hi : r ≤ cap+1 := h.2
  have iden := lattice r v u z shift 1067 835490741380907885849547615013
    rfl rfl (by decide)
  have inv := invert v u z 1067 rfl
  dsimp only [cap, scale] at hi iden
  have hz : z=0 := by omega
  have low : 804285 ≤ v := by omega
  omega

/-- The modular remainder satisfies both strict guards used in the exact scan. -/
theorem remainder_guards {offset v : Int} (hv : 0 ≤ v) (h : AvoidsCap offset v) :
    cap+1 < (offset+step*v)%scale ∧ (offset+step*v)%scale+v+1 < scale-1 := by
  let w := offset+step*v
  have eq := Int.emod_add_mul_ediv w scale
  have bound := Int.emod_lt_of_pos w (show (0:Int)<scale by decide)
  have nonneg := Int.emod_nonneg w (show (scale:Int)≠0 by decide)
  have left := h (w/scale)
  have right := h (w/scale+1)
  change ¬ (-(v+2) ≤ w-scale*(w/scale) ∧ w-scale*(w/scale) ≤ cap+1) at left
  change ¬ (-(v+2) ≤ w-scale*(w/scale+1) ∧ w-scale*(w/scale+1) ≤ cap+1) at right
  change cap+1 < w%scale ∧ w%scale+v+1 < scale-1
  dsimp only [scale, cap] at *
  omega

theorem unshifted_first_hit :
    (step*1047649)%scale=86130763061636674354115778 ∧
    0<(step*1047649)%scale ∧ (step*1047649)%scale+1047649+1<cap := by decide

theorem shifted_first_hit :
    (shift+step*806816)%scale=86038700347744176769099441 ∧
    0<(shift+step*806816)%scale ∧ (shift+step*806816)%scale+806816+1<cap := by decide

end Erdos1052.CertifiedLogRotation
