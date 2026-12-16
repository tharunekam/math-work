import SierpinskiCompleteMinimumData

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SierpinskiCompleteMinimum

private theorem checked576 : ValidRange 576 584 :=
  range_sound (start:=576) (count:=8) (by decide +kernel)

private theorem checked584 : ValidRange 584 592 :=
  range_sound (start:=584) (count:=8) (by decide +kernel)

private theorem checked592 : ValidRange 592 600 :=
  range_sound (start:=592) (count:=8) (by decide +kernel)

private theorem checked600 : ValidRange 600 608 :=
  range_sound (start:=600) (count:=8) (by decide +kernel)

private theorem checked608 : ValidRange 608 616 :=
  range_sound (start:=608) (count:=8) (by decide +kernel)

private theorem checked616 : ValidRange 616 624 :=
  range_sound (start:=616) (count:=8) (by decide +kernel)

private theorem checked624 : ValidRange 624 632 :=
  range_sound (start:=624) (count:=8) (by decide +kernel)

private theorem checked632 : ValidRange 632 640 :=
  range_sound (start:=632) (count:=8) (by decide +kernel)

theorem checkedGroup09 : ValidRange 576 640 :=
  (range_join (range_join (range_join checked576 checked584) (range_join checked592 checked600)) (range_join (range_join checked608 checked616) (range_join checked624 checked632)))

end SierpinskiCompleteMinimum
#print axioms SierpinskiCompleteMinimum.checkedGroup09
