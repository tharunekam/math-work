import lemmas.E1052Session941d.Row686.Final

/-!
Independent literal contracts for original H3 packet 686,
ordinary table index 475, base 15581, exponent 53.
Session: sess-20261214-0559-941d.
Copied from the immutable original signature at
61fa3e91347285df3e135ed9ecc204f34b9a0f56, independently of new proof types.
Original numerical certificates and contributor attribution are preserved.
-/

set_option autoImplicit false

namespace E1052Session941d.Row686Literal

theorem position_literal :
    _root_.WitegRejectedCover.ordinaryRows[475]? = some 15581 ∧
    _root_.WitegNumericInstructions.ordinaryCells[475]? = some 0x780000da38f4049ed7df7fd40007580ec7adbbefffff7fdfff5d7daff6ea3f6b5dea03af7a3ff7bb75f6ba8dd7b7dfdef500018dd6eb476eb6befa83ad747afb46ebaebfeffbb5d474744f5fa03a3a26d13c7fffbfeffaeadd6ed04ffa000204f7fffdff6ffb75ffff7beebfbdaea36f6f7aeef7defaba83bd5db5eed1bedb5f56ed2e :=
  _root_.E1052Session941d.Row686.position

theorem accepted_literal :
    _root_.WitegNumericInstructions.test .ordinary 15581 0x780000da38f4049ed7df7fd40007580ec7adbbefffff7fdfff5d7daff6ea3f6b5dea03af7a3ff7bb75f6ba8dd7b7dfdef500018dd6eb476eb6befa83ad747afb46ebaebfeffbb5d474744f5fa03a3a26d13c7fffbfeffaeadd6ed04ffa000204f7fffdff6ffb75ffff7beebfbdaea36f6f7aeef7defaba83bd5db5eed1bedb5f56ed2e = true :=
  _root_.E1052Session941d.Row686.accepted

theorem closed_literal :
    (_root_.WitegForest.searchMode 15581 53 .ordinary).unresolved = 0 :=
  _root_.E1052Session941d.Row686.closed

end E1052Session941d.Row686Literal
