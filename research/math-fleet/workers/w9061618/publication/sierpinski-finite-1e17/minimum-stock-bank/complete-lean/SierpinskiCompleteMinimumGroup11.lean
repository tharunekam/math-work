import SierpinskiCompleteMinimumData

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SierpinskiCompleteMinimum

private theorem checked704 : ValidRange 704 712 :=
  range_sound (start:=704) (count:=8) (by decide +kernel)

private theorem checked712 : ValidRange 712 720 :=
  range_sound (start:=712) (count:=8) (by decide +kernel)

private theorem checked720 : ValidRange 720 728 :=
  range_sound (start:=720) (count:=8) (by decide +kernel)

private theorem checked728 : ValidRange 728 736 :=
  range_sound (start:=728) (count:=8) (by decide +kernel)

private theorem checked736 : ValidRange 736 744 :=
  range_sound (start:=736) (count:=8) (by decide +kernel)

private theorem checked744 : ValidRange 744 752 :=
  range_sound (start:=744) (count:=8) (by decide +kernel)

private theorem checked752 : ValidRange 752 760 :=
  range_sound (start:=752) (count:=8) (by decide +kernel)

private theorem checked760 : ValidRange 760 768 :=
  range_sound (start:=760) (count:=8) (by decide +kernel)

theorem checkedGroup11 : ValidRange 704 768 :=
  (range_join (range_join (range_join checked704 checked712) (range_join checked720 checked728)) (range_join (range_join checked736 checked744) (range_join checked752 checked760)))

end SierpinskiCompleteMinimum
#print axioms SierpinskiCompleteMinimum.checkedGroup11
