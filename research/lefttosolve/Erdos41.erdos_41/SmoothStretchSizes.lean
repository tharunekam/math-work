module
prelude
public import SmoothStretchPacking

@[expose] public section
namespace Erdos41.SmoothStretchSizes
open CrossingHorizon SmoothStretchPacking

def middle (len : Nat) := len/16
def anchors (d len : Nat) := middle len/(4*d)
def width (K m : Nat) := 4*K*m^2
def block (d K m b len r : Nat) : Stretch :=
  ⟨b,anchors d len,middle len,r,width K m⟩

structure SizeBounds (d len r : Nat) : Prop where
  anchor_pos : 0<anchors d len
  short : r≤middle len
  middle_fit : 16*middle len≤len
  anchor_fit : (4*d)*anchors d len≤middle len
  length_upper : len≤32*middle len
  middle_upper : middle len≤(8*d)*anchors d len

theorem sizes {d len r : Nat} (dp : 0<d) (long : 32*r+256*d+32≤len) : SizeBounds d len r := by
  let t := middle len
  let e := anchors d len
  have mid := Nat.mod_add_div len 16
  change len%16+16*t=len at mid
  have midRem := Nat.mod_lt len (by decide : 0<16)
  have div := Nat.mod_add_div t (4*d)
  change t%(4*d)+(4*d)*e=t at div
  have dpos : 0<4*d := by omega
  have aRem := Nat.mod_lt t dpos
  have ep : 0<e := by
    by_cases ez : e=0
    · rw [ez,Nat.mul_zero] at div
      omega
    · omega
  have below := Nat.le_mul_of_pos_right (4*d) ep
  have upper : t≤(8*d)*e := by
    have eq : (8*d)*e=2*((4*d)*e) := by grind only
    rw [eq]; omega
  refine ⟨ep,?_,?_,?_,?_,upper⟩
  · change r≤t; omega
  · change 16*t≤len; omega
  · change (4*d)*e≤t; omega
  · change len≤32*t; omega

/-- Squared smooth length bounded by a constant multiple of the actual
number of issued anchor-middle-offset tickets. -/
theorem area {d len r : Nat} (dp : 0<d) (long : 32*r+256*d+32≤len) :
    len^2*r≤8192*d*(anchors d len*middle len*r) := by
  let t := middle len
  let e := anchors d len
  have h := sizes dp long
  have upper := Nat.pow_le_pow_left h.length_upper 2
  have eq : (32*t)^2=1024*t^2 := by grind only
  change len^2≤(32*t)^2 at upper
  rw [eq] at upper
  have tcap := Nat.mul_le_mul_right t h.middle_upper
  change t*t≤8*d*e*t at tcap
  have square : t*t=t^2 := by grind only
  rw [square] at tcap
  have both := Nat.le_trans upper (Nat.mul_le_mul_left 1024 tcap)
  have final := Nat.mul_le_mul_right r both
  have tidy : (1024*(8*d*e*t))*r=8192*d*(e*t*r) := by grind only
  rwa [tidy] at final

/-- Every sufficiently long smooth portion of a dyadic rank block
meets all the joint packing hypotheses with window 4KX. -/
theorem good (f : Nat → Nat) {d K m b len r X : Nat} (dp : 0<d)
    (cap : ∀i,f i≤(d*(i+1))^3) (lo : m≤b) (hi : b+len≤2*m)
    (long : 32*r+256*d+32≤len) (volume : m*m*r=X)
    (smooth : ∀j,b≤j → j<b+len → f (j+1)≤f j+K*(j+1)^2) :
    Good f (4*K*X) (block d K m b len r) := by
  let t := middle len
  let e := anchors d len
  have h := sizes dp long
  have dpos : 1≤d := dp
  have et := Nat.mul_le_mul_right e (show 2≤4*d by omega)
  have bounded : 2*e≤t := Nat.le_trans et h.anchor_fit
  have adjust : r*width K m=4*K*X := by rw [←volume]; dsimp [width]; grind only
  have before : 2*e≤b := by
    have raw := h.middle_fit
    change 16*t≤len at raw
    omega
  refine ⟨h.anchor_pos,before,h.short,Nat.le_of_eq adjust,?_,?_⟩
  · intro i _ end_
    have eend : i+1≤2*e := by change i<2*e at end_; omega
    have a := Nat.mul_le_mul_left d eend
    have smaller := Nat.mul_le_mul_left e (show 2*d≤4*d by omega)
    have aeq : d*(2*e)=e*(2*d) := by ac_rfl
    have beq : e*(4*d)=(4*d)*e := Nat.mul_comm _ _
    rw [aeq] at a; rw [beq] at smaller
    exact Nat.le_trans (cap i) (Nat.pow_le_pow_left (Nat.le_trans a (Nat.le_trans smaller h.anchor_fit)) 3)
  · intro j low top
    change j<b+16*t at top
    have inside : j<b+len := Nat.lt_of_lt_of_le top (Nat.add_le_add_left h.middle_fit b)
    have step := smooth j low inside
    have bound := Nat.mul_le_mul_left K (Nat.pow_le_pow_left (show j+1≤2*m by omega) 2)
    have eq : K*(2*m)^2=width K m := by dsimp [width]; grind only
    rw [eq] at bound
    exact Nat.le_trans step (Nat.add_le_add_left bound _)

end Erdos41.SmoothStretchSizes
#print axioms Erdos41.SmoothStretchSizes.sizes
#print axioms Erdos41.SmoothStretchSizes.area
#print axioms Erdos41.SmoothStretchSizes.good
