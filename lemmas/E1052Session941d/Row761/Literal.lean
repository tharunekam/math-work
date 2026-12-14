import lemmas.E1052Session941d.Row761.Final

/-!
Independent literal contracts for original H3 packet 761,
ordinary table index 315, base 11689, exponent 53.
Session: sess-20261214-0559-941d.
Copied from the immutable original signature at
61fa3e91347285df3e135ed9ecc204f34b9a0f56, independently of new proof types.
Original numerical certificates and contributor attribution are preserved.
-/

set_option autoImplicit false

namespace E1052Session941d.Row761Literal

theorem position_literal :
    _root_.WitegRejectedCover.ordinaryRows[315]? = some 11689 ∧
    _root_.WitegNumericInstructions.ordinaryCells[315]? = some 0xfffadbffb776af7ff7ff7ff7ff56f5ffdfff7f7f56ebd7b47bd6000003d680df756f41f54ed77b5d6fbfbfea3ebef7d5ff7fd756878f5da3a09d75b0746ebbbdadebdb6f8275d6b6defdbbd6b7ddefdbb7fb7faffffbfffeab758ed01d18fafc1daebaf6fafbd5fdfd7f6ac75ef7a8ffffb776bead1b49f4778eefafbd5fdfd7f6addeaeb71f5baff5efaead7d5d7ef7a0301b8eebb56dba3abb5d7af7aeeb6f5eddfdfeff7bdf7fb04ffffad75af5beb7bfef7fdbfef5683da031ed6fbedbab5b31 :=
  _root_.E1052Session941d.Row761.position

theorem accepted_literal :
    _root_.WitegNumericInstructions.test .ordinary 11689 0xfffadbffb776af7ff7ff7ff7ff56f5ffdfff7f7f56ebd7b47bd6000003d680df756f41f54ed77b5d6fbfbfea3ebef7d5ff7fd756878f5da3a09d75b0746ebbbdadebdb6f8275d6b6defdbbd6b7ddefdbb7fb7faffffbfffeab758ed01d18fafc1daebaf6fafbd5fdfd7f6ac75ef7a8ffffb776bead1b49f4778eefafbd5fdfd7f6addeaeb71f5baff5efaead7d5d7ef7a0301b8eebb56dba3abb5d7af7aeeb6f5eddfdfeff7bdf7fb04ffffad75af5beb7bfef7fdbfef5683da031ed6fbedbab5b31 = true :=
  _root_.E1052Session941d.Row761.accepted

theorem closed_literal :
    (_root_.WitegForest.searchMode 11689 53 .ordinary).unresolved = 0 :=
  _root_.E1052Session941d.Row761.closed

end E1052Session941d.Row761Literal
