import E128Session82f0.FullExplicit.Assemble
import E128Session82f0.FullExplicit.Baseline.Cell0028
import E128Session82f0.FullExplicit.Baseline.Cell0029

/- Session sess-20261211-2255-82f0. Actual sibling integration prototype.
The original baseline leaves28 and29 occupy opposite sides of mask3568.
This theorem retains exactly their eleven common ancestor rows and
discharges the final split. It is not the complete donor theorem.
Original donor/certificate credit: W9061604/W160/W17/@AmfixXx/@sanchan. -/

set_option autoImplicit false

namespace E128Session82f0.FullExplicit.Baseline.Sibling0028

open E128Session82f0.Compact E128Session82f0.FullExplicit

def system : LinearSystem 32 := (((((((((((d1BaseSystem.append (maskNormal 1724) 20).append (maskNormal 5308) 20).append (maskNormal 5368) 20).append (maskNormal 5788) 20).append (fun i => -maskNormal 1692 i) (-20)).append (fun i => -maskNormal 5496 i) (-20)).append (maskNormal 5182) 20).append (fun i => -maskNormal 6497 i) (-20)).append (fun i => -maskNormal 5406 i) (-20)).append (fun i => -maskNormal 5391 i) (-20)).append (maskNormal 4879) 20)

theorem sound (w : W) (hw : ∀ i, 0 ≤ w i) (hs : system.Holds w) : Good d1Graph w :=
  split_sound system (maskNormal 3568) 20 d1Graph
    Cell0028.sound Cell0029.sound w hw hs

end E128Session82f0.FullExplicit.Baseline.Sibling0028
