import lemmas.E1052Session941d.Row735.Final

/-!
Independent literal contracts for original H3 packet 735,
ordinary table index 548, base 17597, exponent 53.
Session: sess-20261214-0559-941d.
Copied from the immutable original signature at
61fa3e91347285df3e135ed9ecc204f34b9a0f56, independently of new proof types.
Original numerical certificates and contributor attribution are preserved.
-/

set_option autoImplicit false

namespace E1052Session941d.Row735Literal

theorem position_literal :
    _root_.WitegRejectedCover.ordinaryRows[548]? = some 17597 ∧
    _root_.WitegNumericInstructions.ordinaryCells[548]? = some 0xffd7d68feafad7bad7d1fefe8d3d7deaf7d77adb7500747fd5fff7f5683b77aba37dfd7ff7ff576affeffeffeffeaffd6fffbffefed7beafad1fbf7ed5d5eb007daeb7d5faeafabac768000e8ebae8dddfd7fddfeffaaeb7d46d3eae380ebedaead7d7fd6fafdb7a00031b757ac76bd6dbfea0376bdaf7eaebb5ddaf7ae00ebb5eb77d406ed77abaded7aefeff6f77fb1f57ad7d6bdf7bfedff7ab41eb406fd6befadbebab5b2c :=
  _root_.E1052Session941d.Row735.position

theorem accepted_literal :
    _root_.WitegNumericInstructions.test .ordinary 17597 0xffd7d68feafad7bad7d1fefe8d3d7deaf7d77adb7500747fd5fff7f5683b77aba37dfd7ff7ff576affeffeffeffeaffd6fffbffefed7beafad1fbf7ed5d5eb007daeb7d5faeafabac768000e8ebae8dddfd7fddfeffaaeb7d46d3eae380ebedaead7d7fd6fafdb7a00031b757ac76bd6dbfea0376bdaf7eaebb5ddaf7ae00ebb5eb77d406ed77abaded7aefeff6f77fb1f57ad7d6bdf7bfedff7ab41eb406fd6befadbebab5b2c = true :=
  _root_.E1052Session941d.Row735.accepted

theorem closed_literal :
    (_root_.WitegForest.searchMode 17597 53 .ordinary).unresolved = 0 :=
  _root_.E1052Session941d.Row735.closed

end E1052Session941d.Row735Literal
