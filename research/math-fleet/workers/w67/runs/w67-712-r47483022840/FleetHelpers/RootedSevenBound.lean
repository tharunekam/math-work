import FleetHelpers.StationaryPairMargin

namespace FleetHelpers.RootedSevenBound
open FleetHelpers.BoxProductMean FleetHelpers.StationaryPairMargin
noncomputable section

/-- The rational bound obtained from the eight preceding refinement passes and pass 08. -/
def cutoff : ℝ := 55778892526879814636727294311965/100000000000000000000000000000000

theorem combine {α : Type*} (M : Mean α) (c stars edges disjoint one root : α → ℝ) (p : ℝ)
    (majorant : 322560000000000000*p ≤ M.avg c)
    (five : 21*p^5 ≤ M.avg stars) (he : M.avg edges=35*p)
    (h0 : M.avg disjoint=70*p^2) (h1 : M.avg one=315*p^2) (hr : M.avg root=0)
    (columns : ∀ i,147588*c i+471720584574736*stars i+589354332345744*edges i+136976619682504*disjoint i+
        (-43004573332224)*one i+8409913640520*root i ≤ 26554102174835593035216) :
    60721946310461265435*p+(-5048567885045)*p^2+12635372801109*p^5 ≤ 33870028284229072749 := by
  have col : ∀ i,147588*c i+471720584574736*stars i+589354332345744*edges i+
      ((-56543960312504)+9*21502286666112)*disjoint i+(-2*21502286666112)*one i+8409913640520*root i ≤
        147588*179920412317534044+8361715378549344 := by
    intro i
    convert columns i using 1 <;> norm_num <;> ring
  have h := polynomial M c stars edges disjoint one root p 147588 471720584574736 589354332345744
    (-56543960312504) 21502286666112 8409913640520 8361715378549344 (by norm_num) (by norm_num) majorant five he h0 h1 hr col
  nlinarith only [h]

theorem strict {p : ℝ} (hp : p≤1)
    (h : 60721946310461265435*p+(-5048567885045)*p^2+12635372801109*p^5 ≤ 33870028284229072749) : p<cutoff := by
  exact strict_cut (a:=60721946310461265435) (b:=(-5048567885045)) (c:=12635372801109) (k:=33870028284229072749)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [cutoff]) hp h (by norm_num [cutoff])

end
end FleetHelpers.RootedSevenBound
