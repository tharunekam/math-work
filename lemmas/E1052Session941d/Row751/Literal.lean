import lemmas.E1052Session941d.Row751.Final

/-!
Independent literal contracts for original H3 packet 751,
ordinary table index 464, base 15269, exponent 53.
Session: sess-20261214-0559-941d.
Copied from the immutable original signature at
61fa3e91347285df3e135ed9ecc204f34b9a0f56, independently of new proof types.
Original numerical certificates and contributor attribution are preserved.
-/

set_option autoImplicit false

namespace E1052Session941d.Row751Literal

theorem position_literal :
    _root_.WitegRejectedCover.ordinaryRows[464]? = some 15269 ∧
    _root_.WitegNumericInstructions.ordinaryCells[464]? = some 0x3b47683b6d07af5e3aeb7fd477d7a83aef7ea003aa60cdfd6dd75bf5ff7ff7ff7ff57df57ff7ff7ff7ff57d4004e83e8f5a3efffbfbfabeaeafeac7a0dfbf7efdfbf7eadb60efa8e8fab7eb5b6deded5d1d6ef577d40001ff56d75b7ae03ac01daef5da3fead03eadbea0edf57d5f575b7b7b575dffff5bdb007fdff57df5ddbeaed6c01f5b04c4df57f5f5affffbfffeab6dda3aeb46dec75ebaed75d7f5777ff7f7ffdb77bef5dde3df7b7dfbdf7fab44dd76db5fb6fab5b30 :=
  _root_.E1052Session941d.Row751.position

theorem accepted_literal :
    _root_.WitegNumericInstructions.test .ordinary 15269 0x3b47683b6d07af5e3aeb7fd477d7a83aef7ea003aa60cdfd6dd75bf5ff7ff7ff7ff57df57ff7ff7ff7ff57d4004e83e8f5a3efffbfbfabeaeafeac7a0dfbf7efdfbf7eadb60efa8e8fab7eb5b6deded5d1d6ef577d40001ff56d75b7ae03ac01daef5da3fead03eadbea0edf57d5f575b7b7b575dffff5bdb007fdff57df5ddbeaed6c01f5b04c4df57f5f5affffbfffeab6dda3aeb46dec75ebaed75d7f5777ff7f7ffdb77bef5dde3df7b7dfbdf7fab44dd76db5fb6fab5b30 = true :=
  _root_.E1052Session941d.Row751.accepted

theorem closed_literal :
    (_root_.WitegForest.searchMode 15269 53 .ordinary).unresolved = 0 :=
  _root_.E1052Session941d.Row751.closed

end E1052Session941d.Row751Literal
