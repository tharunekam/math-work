/- Draft only: not checked until the complete coverage theorem is available.
   The numeric join and graph bridge have separately passed the pinned checker.
   Do not submit this file as a proof of the infinite original. -/
import W868Draft.ExactTwentyNine
import W868Draft.NineMaskGraph
import W868Draft.NinePositiveVerified
import W868Draft.NineCatalogueStage9Coverage

namespace W868.SmallestNonfold

theorem minima_verified :
    IsLeast {m : Nat | ObstructionSize m} 29 ∧
      IsLeast {n : Nat | ObstructionOrder n} 29 :=
  minima_of_positive_nine
    (W868.NineMasks.positive_nine_of_catalogue W868.NineCatalogue.table9
      W868.NineCatalogue.Stage9Coverage.coverage W868.NineMasks.all_cores)

end W868.SmallestNonfold

#print axioms W868.SmallestNonfold.minima_verified
