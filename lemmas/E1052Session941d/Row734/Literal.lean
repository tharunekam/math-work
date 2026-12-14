import lemmas.E1052Session941d.Row734.Final

/-!
Independent literal contracts for original H3 packet 734,
ordinary table index 342, base 12301, exponent 53.
Session: sess-20261214-0559-941d.
Copied from the immutable original signature at
61fa3e91347285df3e135ed9ecc204f34b9a0f56, independently of new proof types.
Original numerical certificates and contributor attribution are preserved.
-/

set_option autoImplicit false

namespace E1052Session941d.Row734Literal

theorem position_literal :
    _root_.WitegRejectedCover.ordinaryRows[342]? = some 12301 ∧
    _root_.WitegNumericInstructions.ordinaryCells[342]? = some 0x3fb68fdb5fdb5f7f5ae000ffbffeebfab5dfbfaba31daed7b47afaddbefdbbea0ffbffefffd5fd5aebeefeaebbda3adfb76bfabb77ff7f7ffdb407daeb6fd756dbda03df5fb57777d5daebb76ea3ada37d7d5d475893ebed75da0f1f6b7baeb6fdbab6f6ffabb576edf6b75d7aedafb7b7f5fdbbc07def7fd5ded6fbda00f5d75bfafebfabffefffdb7dbb7bdf568eda0eed6b7dfb5f6afb7beb6bbdb06ddaebadd5d5b30 :=
  _root_.E1052Session941d.Row734.position

theorem accepted_literal :
    _root_.WitegNumericInstructions.test .ordinary 12301 0x3fb68fdb5fdb5f7f5ae000ffbffeebfab5dfbfaba31daed7b47afaddbefdbbea0ffbffefffd5fd5aebeefeaebbda3adfb76bfabb77ff7f7ffdb407daeb6fd756dbda03df5fb57777d5daebb76ea3ada37d7d5d475893ebed75da0f1f6b7baeb6fdbab6f6ffabb576edf6b75d7aedafb7b7f5fdbbc07def7fd5ded6fbda00f5d75bfafebfabffefffdb7dbb7bdf568eda0eed6b7dfb5f6afb7beb6bbdb06ddaebadd5d5b30 = true :=
  _root_.E1052Session941d.Row734.accepted

theorem closed_literal :
    (_root_.WitegForest.searchMode 12301 53 .ordinary).unresolved = 0 :=
  _root_.E1052Session941d.Row734.closed

end E1052Session941d.Row734Literal
