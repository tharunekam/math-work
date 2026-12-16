import SierpinskiCompleteMinimumData

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SierpinskiCompleteMinimum

private theorem checked64 : ValidRange 64 72 :=
  range_sound (start:=64) (count:=8) (by decide +kernel)

private theorem checked72 : ValidRange 72 80 :=
  range_sound (start:=72) (count:=8) (by decide +kernel)

private theorem checked80 : ValidRange 80 88 :=
  range_sound (start:=80) (count:=8) (by decide +kernel)

private theorem checked88 : ValidRange 88 96 :=
  range_sound (start:=88) (count:=8) (by decide +kernel)

private theorem checked96 : ValidRange 96 104 :=
  range_sound (start:=96) (count:=8) (by decide +kernel)

private theorem checked104 : ValidRange 104 112 :=
  range_sound (start:=104) (count:=8) (by decide +kernel)

private theorem checked112 : ValidRange 112 120 :=
  range_sound (start:=112) (count:=8) (by decide +kernel)

private theorem checked120 : ValidRange 120 128 :=
  range_sound (start:=120) (count:=8) (by decide +kernel)

theorem checkedGroup01 : ValidRange 64 128 :=
  (range_join (range_join (range_join checked64 checked72) (range_join checked80 checked88)) (range_join (range_join checked96 checked104) (range_join checked112 checked120)))

end SierpinskiCompleteMinimum
#print axioms SierpinskiCompleteMinimum.checkedGroup01
