import E19PrunedH3Assembly
import E19RegisteredPalette

namespace E19PrunedH3Assembly

theorem registered (six : ExactAt 6) (seven : ExactAt 7) (eight : ExactAt 8)
    (nine : ExactAt 9) (ten : ExactAt 10) (eleven : ExactAt 11) : E19RegisteredPalette.H3 :=
  E19RegisteredPalette.classified_H3 (all_geometry six seven eight nine ten eleven)

end E19PrunedH3Assembly
#print axioms E19PrunedH3Assembly.registered
