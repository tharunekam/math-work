import IncrementalTwelve

namespace Erdos142Interval90.IncrementalTwelve
open FourTermInterval Erdos142Interval90.PhysicalDecision

/-- Thirty-two original catalogue words spanning its numeric order. -/
def pilotWords : List Nat := [677277092315,10392237246311,13426566366135,15088232280301,15843819887813,16278537474741,20577531069341,22975958551789,24425566766647,24865773522029,25166681748909,25343064333403,25530014368695,27673299393083,28372599442894,29083385401915,29489360569015,29871735902950,30107911067367,30264840850203,30331167310775,30984639697511,31285026269415,31576747530423,31731393518647,31783352276391,31804261597851,32134969647578,32496818991467,32584656492091,32676125137079,32678057892314]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem accepted : pilotWords.all good = true := by decide +kernel

theorem pilot {s : Nat → Bool} {word : Nat} (member : word ∈ pilotWords)
    (free : Free s 90) (held : Known s word) : count s 45 45 ≤ 18 :=
  good_sound free held (List.all_eq_true.mp accepted word member)

#print axioms pilot
end Erdos142Interval90.IncrementalTwelve
