import E19PrunedMiddleGeometry
import E19FilteredPalette8
import E19FilteredPalette9

namespace E19PrunedMiddle
open E19SurvivorSafety E19PrunedH3Assembly

theorem eight : ExactAt 8 :=
  fun rows legal nd size => classify (eight_alternative rows legal nd size) legal E19FilteredPalette8.covers

theorem nine : ExactAt 9 :=
  fun rows legal nd size => classify (nine_alternative rows legal nd size) legal E19FilteredPalette9.covers

end E19PrunedMiddle
#print axioms E19PrunedMiddle.eight
#print axioms E19PrunedMiddle.nine
