import SierpinskiCompleteMinimumData

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SierpinskiCompleteMinimum

private theorem checked768 : ValidRange 768 776 :=
  range_sound (start:=768) (count:=8) (by decide +kernel)

private theorem checked776 : ValidRange 776 784 :=
  range_sound (start:=776) (count:=8) (by decide +kernel)

private theorem checked784 : ValidRange 784 792 :=
  range_sound (start:=784) (count:=8) (by decide +kernel)

private theorem checked792 : ValidRange 792 800 :=
  range_sound (start:=792) (count:=8) (by decide +kernel)

private theorem checked800 : ValidRange 800 808 :=
  range_sound (start:=800) (count:=8) (by decide +kernel)

private theorem checked808 : ValidRange 808 816 :=
  range_sound (start:=808) (count:=8) (by decide +kernel)

private theorem checked816 : ValidRange 816 824 :=
  range_sound (start:=816) (count:=8) (by decide +kernel)

private theorem checked824 : ValidRange 824 832 :=
  range_sound (start:=824) (count:=8) (by decide +kernel)

theorem checkedGroup12 : ValidRange 768 832 :=
  (range_join (range_join (range_join checked768 checked776) (range_join checked784 checked792)) (range_join (range_join checked800 checked808) (range_join checked816 checked824)))

end SierpinskiCompleteMinimum
#print axioms SierpinskiCompleteMinimum.checkedGroup12
