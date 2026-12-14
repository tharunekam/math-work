import lemmas.E1052Session941d.Row685.Final

/-!
Independent literal contracts for original H3 packet 685,
ordinary table index 670, base 20521, exponent 53.
Session: sess-20261214-0559-941d.
Copied from the immutable original signature at
61fa3e91347285df3e135ed9ecc204f34b9a0f56, independently of new proof types.
Original numerical certificates and contributor attribution are preserved.
-/

set_option autoImplicit false

namespace E1052Session941d.Row685Literal

theorem position_literal :
    _root_.WitegRejectedCover.ordinaryRows[670]? = some 20521 ∧
    _root_.WitegNumericInstructions.ordinaryCells[670]? = some 0x7bdafb58000c1d10275c759b73fdff7fd47aeebb7baffffbfffeeac1b6daf47fffffffbfffffffeffffbfffeab6c6ed01f6b68d8dd6f5ed6bddbfed00013badfaddafa3b7bf577abd1bf5a26ff7fd7d6bedff575ff6afa8f7d75efae3df5f6edf5ff7fdd5eafac1fafadf75baf76b6f7af7bb7fdbec7beef7d5a0ded75fedbab5b31 :=
  _root_.E1052Session941d.Row685.position

theorem accepted_literal :
    _root_.WitegNumericInstructions.test .ordinary 20521 0x7bdafb58000c1d10275c759b73fdff7fd47aeebb7baffffbfffeeac1b6daf47fffffffbfffffffeffffbfffeab6c6ed01f6b68d8dd6f5ed6bddbfed00013badfaddafa3b7bf577abd1bf5a26ff7fd7d6bedff575ff6afa8f7d75efae3df5f6edf5ff7fdd5eafac1fafadf75baf76b6f7af7bb7fdbec7beef7d5a0ded75fedbab5b31 = true :=
  _root_.E1052Session941d.Row685.accepted

theorem closed_literal :
    (_root_.WitegForest.searchMode 20521 53 .ordinary).unresolved = 0 :=
  _root_.E1052Session941d.Row685.closed

end E1052Session941d.Row685Literal
