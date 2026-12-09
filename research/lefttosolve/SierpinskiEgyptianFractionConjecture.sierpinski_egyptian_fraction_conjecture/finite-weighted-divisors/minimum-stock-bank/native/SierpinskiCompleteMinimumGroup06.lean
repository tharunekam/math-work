import SierpinskiCompleteMinimumData

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SierpinskiCompleteMinimum

private theorem checked384 : ValidRange 384 392 :=
  range_sound (start:=384) (count:=8) (by decide +kernel)

private theorem checked392 : ValidRange 392 400 :=
  range_sound (start:=392) (count:=8) (by decide +kernel)

private theorem checked400 : ValidRange 400 408 :=
  range_sound (start:=400) (count:=8) (by decide +kernel)

private theorem checked408 : ValidRange 408 416 :=
  range_sound (start:=408) (count:=8) (by decide +kernel)

private theorem checked416 : ValidRange 416 424 :=
  range_sound (start:=416) (count:=8) (by decide +kernel)

private theorem checked424 : ValidRange 424 432 :=
  range_sound (start:=424) (count:=8) (by decide +kernel)

private theorem checked432 : ValidRange 432 440 :=
  range_sound (start:=432) (count:=8) (by decide +kernel)

private theorem checked440 : ValidRange 440 448 :=
  range_sound (start:=440) (count:=8) (by decide +kernel)

theorem checkedGroup06 : ValidRange 384 448 :=
  (range_join (range_join (range_join checked384 checked392) (range_join checked400 checked408)) (range_join (range_join checked416 checked424) (range_join checked432 checked440)))

end SierpinskiCompleteMinimum
#print axioms SierpinskiCompleteMinimum.checkedGroup06
