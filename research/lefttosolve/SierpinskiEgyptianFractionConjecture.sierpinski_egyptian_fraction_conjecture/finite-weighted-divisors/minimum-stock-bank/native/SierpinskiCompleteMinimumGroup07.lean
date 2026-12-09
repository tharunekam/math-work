import SierpinskiCompleteMinimumData

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SierpinskiCompleteMinimum

private theorem checked448 : ValidRange 448 456 :=
  range_sound (start:=448) (count:=8) (by decide +kernel)

private theorem checked456 : ValidRange 456 464 :=
  range_sound (start:=456) (count:=8) (by decide +kernel)

private theorem checked464 : ValidRange 464 472 :=
  range_sound (start:=464) (count:=8) (by decide +kernel)

private theorem checked472 : ValidRange 472 480 :=
  range_sound (start:=472) (count:=8) (by decide +kernel)

private theorem checked480 : ValidRange 480 488 :=
  range_sound (start:=480) (count:=8) (by decide +kernel)

private theorem checked488 : ValidRange 488 496 :=
  range_sound (start:=488) (count:=8) (by decide +kernel)

private theorem checked496 : ValidRange 496 504 :=
  range_sound (start:=496) (count:=8) (by decide +kernel)

private theorem checked504 : ValidRange 504 512 :=
  range_sound (start:=504) (count:=8) (by decide +kernel)

theorem checkedGroup07 : ValidRange 448 512 :=
  (range_join (range_join (range_join checked448 checked456) (range_join checked464 checked472)) (range_join (range_join checked480 checked488) (range_join checked496 checked504)))

end SierpinskiCompleteMinimum
#print axioms SierpinskiCompleteMinimum.checkedGroup07
