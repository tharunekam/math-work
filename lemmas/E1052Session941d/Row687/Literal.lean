import lemmas.E1052Session941d.Row687.Final

/-!
Independent literal contracts for original H3 packet 687,
ordinary table index 32, base 3637, exponent 53.
Session: sess-20261214-0559-941d.
Copied from the immutable original signature at
61fa3e91347285df3e135ed9ecc204f34b9a0f56, independently of new proof types.
Original numerical certificates and contributor attribution are preserved.
-/

set_option autoImplicit false

namespace E1052Session941d.Row687Literal

theorem position_literal :
    _root_.WitegRejectedCover.ordinaryRows[32]? = some 3637 ∧
    _root_.WitegNumericInstructions.ordinaryCells[32]? = some 0x7800eb8313d10ebad1d13dff7fdff51ebbaef7d47dabaf5deedefaffbfeffb7defab50ceba03a0dd600c7589278ffff1fffeffffa03a3aeb75feebfdff5ffff7fffdffff7fffd56eb7683dffff57fffdbbb40013ba7ef401dee9ddef4777bf7fbfffea0273efaffffbfffebfffeddaffffaff7fd5fb51b7b7bd777bef7d5a37db6b5b2f :=
  _root_.E1052Session941d.Row687.position

theorem accepted_literal :
    _root_.WitegNumericInstructions.test .ordinary 3637 0x7800eb8313d10ebad1d13dff7fdff51ebbaef7d47dabaf5deedefaffbfeffb7defab50ceba03a0dd600c7589278ffff1fffeffffa03a3aeb75feebfdff5ffff7fffdffff7fffd56eb7683dffff57fffdbbb40013ba7ef401dee9ddef4777bf7fbfffea0273efaffffbfffebfffeddaffffaff7fd5fb51b7b7bd777bef7d5a37db6b5b2f = true :=
  _root_.E1052Session941d.Row687.accepted

theorem closed_literal :
    (_root_.WitegForest.searchMode 3637 53 .ordinary).unresolved = 0 :=
  _root_.E1052Session941d.Row687.closed

end E1052Session941d.Row687Literal
