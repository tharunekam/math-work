import lemmas.E1052Session941d.Row750.Final

/-!
Independent literal contracts for original H3 packet 750,
ordinary table index 651, base 20101, exponent 53.
Session: sess-20261214-0559-941d.
Copied from the immutable original signature at
61fa3e91347285df3e135ed9ecc204f34b9a0f56, independently of new proof types.
Original numerical certificates and contributor attribution are preserved.
-/

set_option autoImplicit false

namespace E1052Session941d.Row750Literal

theorem position_literal :
    _root_.WitegRejectedCover.ordinaryRows[651]? = some 20101 ∧
    _root_.WitegNumericInstructions.ordinaryCells[651]? = some 0xeba3756dd40775d07b5feff547befbefdf7eaed7bdafdafb6800ddbdef7bf6bfea8ebb407daeb75adf5afae8ffab5ebabeaeb5dafa8ebb4007aaeb68fab401feffabab5defab6ddb5f57bb7fdafa80edd75f577dad8ef5adbbea3b6faddefbadbd76b1f5f6b7defed7d1dea0ebaf1b8faddd5bad75ebdef5effdabaeb5b7d6beff5beb6f7af7bb7fd8edeb7d68eb763eaf7d756ebdebdeeedff6fb0075e8fd5b77a3df74f7ddef7bbeeff5680ed7b475fedd7fb6ffb7ab5b34 :=
  _root_.E1052Session941d.Row750.position

theorem accepted_literal :
    _root_.WitegNumericInstructions.test .ordinary 20101 0xeba3756dd40775d07b5feff547befbefdf7eaed7bdafdafb6800ddbdef7bf6bfea8ebb407daeb75adf5afae8ffab5ebabeaeb5dafa8ebb4007aaeb68fab401feffabab5defab6ddb5f57bb7fdafa80edd75f577dad8ef5adbbea3b6faddefbadbd76b1f5f6b7defed7d1dea0ebaf1b8faddd5bad75ebdef5effdabaeb5b7d6beff5beb6f7af7bb7fd8edeb7d68eb763eaf7d756ebdebdeeedff6fb0075e8fd5b77a3df74f7ddef7bbeeff5680ed7b475fedd7fb6ffb7ab5b34 = true :=
  _root_.E1052Session941d.Row750.accepted

theorem closed_literal :
    (_root_.WitegForest.searchMode 20101 53 .ordinary).unresolved = 0 :=
  _root_.E1052Session941d.Row750.closed

end E1052Session941d.Row750Literal
