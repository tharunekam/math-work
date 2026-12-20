import SierpinskiCompleteMinimumData

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SierpinskiCompleteMinimum

private theorem checked512 : ValidRange 512 520 :=
  range_sound (start:=512) (count:=8) (by decide +kernel)

private theorem checked520 : ValidRange 520 528 :=
  range_sound (start:=520) (count:=8) (by decide +kernel)

private theorem checked528 : ValidRange 528 536 :=
  range_sound (start:=528) (count:=8) (by decide +kernel)

private theorem checked536 : ValidRange 536 544 :=
  range_sound (start:=536) (count:=8) (by decide +kernel)

private theorem checked544 : ValidRange 544 552 :=
  range_sound (start:=544) (count:=8) (by decide +kernel)

private theorem checked552 : ValidRange 552 560 :=
  range_sound (start:=552) (count:=8) (by decide +kernel)

private theorem checked560 : ValidRange 560 568 :=
  range_sound (start:=560) (count:=8) (by decide +kernel)

private theorem checked568 : ValidRange 568 576 :=
  range_sound (start:=568) (count:=8) (by decide +kernel)

theorem checkedGroup08 : ValidRange 512 576 :=
  (range_join (range_join (range_join checked512 checked520) (range_join checked528 checked536)) (range_join (range_join checked544 checked552) (range_join checked560 checked568)))

end SierpinskiCompleteMinimum
#print axioms SierpinskiCompleteMinimum.checkedGroup08
