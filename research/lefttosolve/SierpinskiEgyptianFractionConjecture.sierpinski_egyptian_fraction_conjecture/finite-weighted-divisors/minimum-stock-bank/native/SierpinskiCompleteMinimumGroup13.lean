import SierpinskiCompleteMinimumData

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SierpinskiCompleteMinimum

private theorem checked832 : ValidRange 832 840 :=
  range_sound (start:=832) (count:=8) (by decide +kernel)

private theorem checked840 : ValidRange 840 848 :=
  range_sound (start:=840) (count:=8) (by decide +kernel)

private theorem checked848 : ValidRange 848 856 :=
  range_sound (start:=848) (count:=8) (by decide +kernel)

private theorem checked856 : ValidRange 856 859 :=
  range_sound (start:=856) (count:=3) (by decide +kernel)

theorem checkedGroup13 : ValidRange 832 859 :=
  (range_join (range_join checked832 checked840) (range_join checked848 checked856))

end SierpinskiCompleteMinimum
#print axioms SierpinskiCompleteMinimum.checkedGroup13
