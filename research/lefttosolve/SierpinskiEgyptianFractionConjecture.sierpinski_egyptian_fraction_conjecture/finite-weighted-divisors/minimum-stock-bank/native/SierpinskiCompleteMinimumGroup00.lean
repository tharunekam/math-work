import SierpinskiCompleteMinimumData

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SierpinskiCompleteMinimum

private theorem checked0 : ValidRange 0 8 :=
  range_sound (start:=0) (count:=8) (by decide +kernel)

private theorem checked8 : ValidRange 8 16 :=
  range_sound (start:=8) (count:=8) (by decide +kernel)

private theorem checked16 : ValidRange 16 24 :=
  range_sound (start:=16) (count:=8) (by decide +kernel)

private theorem checked24 : ValidRange 24 32 :=
  range_sound (start:=24) (count:=8) (by decide +kernel)

private theorem checked32 : ValidRange 32 40 :=
  range_sound (start:=32) (count:=8) (by decide +kernel)

private theorem checked40 : ValidRange 40 48 :=
  range_sound (start:=40) (count:=8) (by decide +kernel)

private theorem checked48 : ValidRange 48 56 :=
  range_sound (start:=48) (count:=8) (by decide +kernel)

private theorem checked56 : ValidRange 56 64 :=
  range_sound (start:=56) (count:=8) (by decide +kernel)

theorem checkedGroup00 : ValidRange 0 64 :=
  (range_join (range_join (range_join checked0 checked8) (range_join checked16 checked24)) (range_join (range_join checked32 checked40) (range_join checked48 checked56)))

end SierpinskiCompleteMinimum
#print axioms SierpinskiCompleteMinimum.checkedGroup00
