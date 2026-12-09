import SierpinskiCompleteMinimumData

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SierpinskiCompleteMinimum

private theorem checked320 : ValidRange 320 328 :=
  range_sound (start:=320) (count:=8) (by decide +kernel)

private theorem checked328 : ValidRange 328 336 :=
  range_sound (start:=328) (count:=8) (by decide +kernel)

private theorem checked336 : ValidRange 336 344 :=
  range_sound (start:=336) (count:=8) (by decide +kernel)

private theorem checked344 : ValidRange 344 352 :=
  range_sound (start:=344) (count:=8) (by decide +kernel)

private theorem checked352 : ValidRange 352 360 :=
  range_sound (start:=352) (count:=8) (by decide +kernel)

private theorem checked360 : ValidRange 360 368 :=
  range_sound (start:=360) (count:=8) (by decide +kernel)

private theorem checked368 : ValidRange 368 376 :=
  range_sound (start:=368) (count:=8) (by decide +kernel)

private theorem checked376 : ValidRange 376 384 :=
  range_sound (start:=376) (count:=8) (by decide +kernel)

theorem checkedGroup05 : ValidRange 320 384 :=
  (range_join (range_join (range_join checked320 checked328) (range_join checked336 checked344)) (range_join (range_join checked352 checked360) (range_join checked368 checked376)))

end SierpinskiCompleteMinimum
#print axioms SierpinskiCompleteMinimum.checkedGroup05
