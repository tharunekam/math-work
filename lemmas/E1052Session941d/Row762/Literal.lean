import lemmas.E1052Session941d.Row762.Final

/-!
Independent literal contracts for original H3 packet 762,
ordinary table index 716, base 21617, exponent 53.
Session: sess-20261214-0559-941d.
Copied from the immutable original signature at
61fa3e91347285df3e135ed9ecc204f34b9a0f56, independently of new proof types.
Original numerical certificates and contributor attribution are preserved.
-/

set_option autoImplicit false

namespace E1052Session941d.Row762Literal

theorem position_literal :
    _root_.WitegRejectedCover.ordinaryRows[716]? = some 21617 ∧
    _root_.WitegNumericInstructions.ordinaryCells[716]? = some 0x3a00ebebadeb6bdfa83abd4f68fa37daefafdfbf6bed018eb5ebfbfbdafef6bed5eae0000e8e8eedfb63e837d5b77aebf6c7fd5b7dea3efb53daeaddeda3b68dfb701d6f5d6f5b01d7d1beb5eb77d1d1d1ddbf6c7d06fab6ef5d7ed8ffab6fbd7df6fbf7ef6f6fbdbdf7df6f5fda80fbeaeb6edaf5ff6ad8f7f575dafafadaedb475b46ed5ddbdbd7778003eda26ededafb6bdb68ed7a02075756dafbfdafb5afb5d6b7f7b1ddebf5eafeff6ddeddef7d5a3b5daef6deafb60f51b1d6d75adaeadd31 :=
  _root_.E1052Session941d.Row762.position

theorem accepted_literal :
    _root_.WitegNumericInstructions.test .ordinary 21617 0x3a00ebebadeb6bdfa83abd4f68fa37daefafdfbf6bed018eb5ebfbfbdafef6bed5eae0000e8e8eedfb63e837d5b77aebf6c7fd5b7dea3efb53daeaddeda3b68dfb701d6f5d6f5b01d7d1beb5eb77d1d1d1ddbf6c7d06fab6ef5d7ed8ffab6fbd7df6fbf7ef6f6fbdbdf7df6f5fda80fbeaeb6edaf5ff6ad8f7f575dafafadaedb475b46ed5ddbdbd7778003eda26ededafb6bdb68ed7a02075756dafbfdafb5afb5d6b7f7b1ddebf5eafeff6ddeddef7d5a3b5daef6deafb60f51b1d6d75adaeadd31 = true :=
  _root_.E1052Session941d.Row762.accepted

theorem closed_literal :
    (_root_.WitegForest.searchMode 21617 53 .ordinary).unresolved = 0 :=
  _root_.E1052Session941d.Row762.closed

end E1052Session941d.Row762Literal
