import SierpinskiCompleteMinimumData

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SierpinskiCompleteMinimum

private theorem checked192 : ValidRange 192 200 :=
  range_sound (start:=192) (count:=8) (by decide +kernel)

private theorem checked200 : ValidRange 200 208 :=
  range_sound (start:=200) (count:=8) (by decide +kernel)

private theorem checked208 : ValidRange 208 216 :=
  range_sound (start:=208) (count:=8) (by decide +kernel)

private theorem checked216 : ValidRange 216 224 :=
  range_sound (start:=216) (count:=8) (by decide +kernel)

private theorem checked224 : ValidRange 224 232 :=
  range_sound (start:=224) (count:=8) (by decide +kernel)

private theorem checked232 : ValidRange 232 240 :=
  range_sound (start:=232) (count:=8) (by decide +kernel)

private theorem checked240 : ValidRange 240 248 :=
  range_sound (start:=240) (count:=8) (by decide +kernel)

private theorem checked248 : ValidRange 248 256 :=
  range_sound (start:=248) (count:=8) (by decide +kernel)

theorem checkedGroup03 : ValidRange 192 256 :=
  (range_join (range_join (range_join checked192 checked200) (range_join checked208 checked216)) (range_join (range_join checked224 checked232) (range_join checked240 checked248)))

end SierpinskiCompleteMinimum
#print axioms SierpinskiCompleteMinimum.checkedGroup03
