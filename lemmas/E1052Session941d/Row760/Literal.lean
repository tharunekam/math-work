import lemmas.E1052Session941d.Row760.Final

/-!
Independent literal contracts for original H3 packet 760,
ordinary table index 103, base 5897, exponent 53.
Session: sess-20261214-0559-941d.
Copied from the immutable original signature at
61fa3e91347285df3e135ed9ecc204f34b9a0f56, independently of new proof types.
Original numerical certificates and contributor attribution are preserved.
-/

set_option autoImplicit false

namespace E1052Session941d.Row760Literal

theorem position_literal :
    _root_.WitegRejectedCover.ordinaryRows[103]? = some 5897 ∧
    _root_.WitegNumericInstructions.ordinaryCells[103]? = some 0x3b400756fe8d75f7f46bafbfafaea00f5adbaeebba9b1b757fd5f51daf7f5ae00009b5dadba00eb89b75a75ed71d7b5dfabdedd0ddb7ed7fd44ddafbb5bbbfefefffbfafffb501f7d5dadbfafad7fdab6df5aeed1d6d18f563ed8fb6036ddd6ebaea376bb5ad77fab5dbb7db6b1fafadf57b7d5befebfb7780875f7eda000e0fbfa00926d1eb6dfbfafeb7ffdec75ff51db7af7af5f5f577afafeafffbfff6df6edef7d5a3b6803dbd5d0183a3a03a369bbb6ef575d5f6c75ddb1fbeaebadd5d5b33 :=
  _root_.E1052Session941d.Row760.position

theorem accepted_literal :
    _root_.WitegNumericInstructions.test .ordinary 5897 0x3b400756fe8d75f7f46bafbfafaea00f5adbaeebba9b1b757fd5f51daf7f5ae00009b5dadba00eb89b75a75ed71d7b5dfabdedd0ddb7ed7fd44ddafbb5bbbfefefffbfafffb501f7d5dadbfafad7fdab6df5aeed1d6d18f563ed8fb6036ddd6ebaea376bb5ad77fab5dbb7db6b1fafadf57b7d5befebfb7780875f7eda000e0fbfa00926d1eb6dfbfafeb7ffdec75ff51db7af7af5f5f577afafeafffbfff6df6edef7d5a3b6803dbd5d0183a3a03a369bbb6ef575d5f6c75ddb1fbeaebadd5d5b33 = true :=
  _root_.E1052Session941d.Row760.accepted

theorem closed_literal :
    (_root_.WitegForest.searchMode 5897 53 .ordinary).unresolved = 0 :=
  _root_.E1052Session941d.Row760.closed

end E1052Session941d.Row760Literal
