import SierpinskiCompleteMinimumData

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SierpinskiCompleteMinimum

private theorem checked640 : ValidRange 640 648 :=
  range_sound (start:=640) (count:=8) (by decide +kernel)

private theorem checked648 : ValidRange 648 656 :=
  range_sound (start:=648) (count:=8) (by decide +kernel)

private theorem checked656 : ValidRange 656 664 :=
  range_sound (start:=656) (count:=8) (by decide +kernel)

private theorem checked664 : ValidRange 664 672 :=
  range_sound (start:=664) (count:=8) (by decide +kernel)

private theorem checked672 : ValidRange 672 680 :=
  range_sound (start:=672) (count:=8) (by decide +kernel)

private theorem checked680 : ValidRange 680 688 :=
  range_sound (start:=680) (count:=8) (by decide +kernel)

private theorem checked688 : ValidRange 688 696 :=
  range_sound (start:=688) (count:=8) (by decide +kernel)

private theorem checked696 : ValidRange 696 704 :=
  range_sound (start:=696) (count:=8) (by decide +kernel)

theorem checkedGroup10 : ValidRange 640 704 :=
  (range_join (range_join (range_join checked640 checked648) (range_join checked656 checked664)) (range_join (range_join checked672 checked680) (range_join checked688 checked696)))

end SierpinskiCompleteMinimum
#print axioms SierpinskiCompleteMinimum.checkedGroup10
