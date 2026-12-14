import lemmas.E1052Session941d.Row732.Final

/-!
Independent literal contracts for original H3 packet 732,
ordinary table index 834, base 24593, exponent 53.
Session: sess-20261214-0559-941d.
Copied from the immutable original signature at
61fa3e91347285df3e135ed9ecc204f34b9a0f56, independently of new proof types.
Original numerical certificates and contributor attribution are preserved.
-/

set_option autoImplicit false

namespace E1052Session941d.Row732Literal

theorem position_literal :
    _root_.WitegRejectedCover.ordinaryRows[834]? = some 24593 ∧
    _root_.WitegNumericInstructions.ordinaryCells[834]? = some 0x3bb7af5deb0007fdff577bead80c06e8ebad7fffdffff55baf5f51da0000fadfa37efbeaf6bfab001bad3775d5eb5dac18e8df5adf01ff7fdffbfed58ebc7c07d47d5b7d4018e8dd7bf7efdfbf7ef5076b68ed7540ffbfeffdff6ac75e3e03ea3eaefabefdfbd5efbd000001f5d0006fa8fad1f56fbaf7d5f5136bab6bafaf5badebef575ebdebbd7bfbdeffb1ddfbeffb7fdead076b7adebd57a3afb6b7ddbab5b30 :=
  _root_.E1052Session941d.Row732.position

theorem accepted_literal :
    _root_.WitegNumericInstructions.test .ordinary 24593 0x3bb7af5deb0007fdff577bead80c06e8ebad7fffdffff55baf5f51da0000fadfa37efbeaf6bfab001bad3775d5eb5dac18e8df5adf01ff7fdffbfed58ebc7c07d47d5b7d4018e8dd7bf7efdfbf7ef5076b68ed7540ffbfeffdff6ac75e3e03ea3eaefabefdfbd5efbd000001f5d0006fa8fad1f56fbaf7d5f5136bab6bafaf5badebef575ebdebbd7bfbdeffb1ddfbeffb7fdead076b7adebd57a3afb6b7ddbab5b30 = true :=
  _root_.E1052Session941d.Row732.accepted

theorem closed_literal :
    (_root_.WitegForest.searchMode 24593 53 .ordinary).unresolved = 0 :=
  _root_.E1052Session941d.Row732.closed

end E1052Session941d.Row732Literal
