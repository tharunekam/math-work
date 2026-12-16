import SierpinskiCompleteMinimumData

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SierpinskiCompleteMinimum

private theorem checked128 : ValidRange 128 136 :=
  range_sound (start:=128) (count:=8) (by decide +kernel)

private theorem checked136 : ValidRange 136 144 :=
  range_sound (start:=136) (count:=8) (by decide +kernel)

private theorem checked144 : ValidRange 144 152 :=
  range_sound (start:=144) (count:=8) (by decide +kernel)

private theorem checked152 : ValidRange 152 160 :=
  range_sound (start:=152) (count:=8) (by decide +kernel)

private theorem checked160 : ValidRange 160 168 :=
  range_sound (start:=160) (count:=8) (by decide +kernel)

private theorem checked168 : ValidRange 168 176 :=
  range_sound (start:=168) (count:=8) (by decide +kernel)

private theorem checked176 : ValidRange 176 184 :=
  range_sound (start:=176) (count:=8) (by decide +kernel)

private theorem checked184 : ValidRange 184 192 :=
  range_sound (start:=184) (count:=8) (by decide +kernel)

theorem checkedGroup02 : ValidRange 128 192 :=
  (range_join (range_join (range_join checked128 checked136) (range_join checked144 checked152)) (range_join (range_join checked160 checked168) (range_join checked176 checked184)))

end SierpinskiCompleteMinimum
#print axioms SierpinskiCompleteMinimum.checkedGroup02
