import SierpinskiCompleteMinimumData

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SierpinskiCompleteMinimum

private theorem checked256 : ValidRange 256 264 :=
  range_sound (start:=256) (count:=8) (by decide +kernel)

private theorem checked264 : ValidRange 264 272 :=
  range_sound (start:=264) (count:=8) (by decide +kernel)

private theorem checked272 : ValidRange 272 280 :=
  range_sound (start:=272) (count:=8) (by decide +kernel)

private theorem checked280 : ValidRange 280 288 :=
  range_sound (start:=280) (count:=8) (by decide +kernel)

private theorem checked288 : ValidRange 288 296 :=
  range_sound (start:=288) (count:=8) (by decide +kernel)

private theorem checked296 : ValidRange 296 304 :=
  range_sound (start:=296) (count:=8) (by decide +kernel)

private theorem checked304 : ValidRange 304 312 :=
  range_sound (start:=304) (count:=8) (by decide +kernel)

private theorem checked312 : ValidRange 312 320 :=
  range_sound (start:=312) (count:=8) (by decide +kernel)

theorem checkedGroup04 : ValidRange 256 320 :=
  (range_join (range_join (range_join checked256 checked264) (range_join checked272 checked280)) (range_join (range_join checked288 checked296) (range_join checked304 checked312)))

end SierpinskiCompleteMinimum
#print axioms SierpinskiCompleteMinimum.checkedGroup04
