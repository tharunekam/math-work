import lemmas.E1052Session941d.Row748.Final

/-!
Independent literal contracts for original H3 packet 748,
ordinary table index 747, base 22369, exponent 53.
Session: sess-20261214-0559-941d.
Copied from the immutable original signature at
61fa3e91347285df3e135ed9ecc204f34b9a0f56, independently of new proof types.
Original numerical certificates and contributor attribution are preserved.
-/

set_option autoImplicit false

namespace E1052Session941d.Row748Literal

theorem position_literal :
    _root_.WitegRejectedCover.ordinaryRows[747]? = some 22369 ∧
    _root_.WitegNumericInstructions.ordinaryCells[747]? = some 0x1ec06eaebd7efdfa83dfa9dedeaeeb776b7d5add001faf7d5a6f68fbedeae89fbead269bda0f7ed7f56243b5bd53d3dfb5ffff56bbda0093d7f7f575e83efabadbf5ff6adbfeaeda03efb5ea3ada375776003bd41df6efabafabafa3ebb5da000febb5ed7aeea003fbfaebbaee8ff1fb75d7f7ffddd75fdeefabfaf5ff575f47d76bb5f5bdf6b77bea0f6faebfeb7fd6fdf56ff5a3dc7beebfeaef7f5fff6bfbfaeefbd777beffabdb77bdef7f6f7fab407475f6fb6fab5b2a :=
  _root_.E1052Session941d.Row748.position

theorem accepted_literal :
    _root_.WitegNumericInstructions.test .ordinary 22369 0x1ec06eaebd7efdfa83dfa9dedeaeeb776b7d5add001faf7d5a6f68fbedeae89fbead269bda0f7ed7f56243b5bd53d3dfb5ffff56bbda0093d7f7f575e83efabadbf5ff6adbfeaeda03efb5ea3ada375776003bd41df6efabafabafa3ebb5da000febb5ed7aeea003fbfaebbaee8ff1fb75d7f7ffddd75fdeefabfaf5ff575f47d76bb5f5bdf6b77bea0f6faebfeb7fd6fdf56ff5a3dc7beebfeaef7f5fff6bfbfaeefbd777beffabdb77bdef7f6f7fab407475f6fb6fab5b2a = true :=
  _root_.E1052Session941d.Row748.accepted

theorem closed_literal :
    (_root_.WitegForest.searchMode 22369 53 .ordinary).unresolved = 0 :=
  _root_.E1052Session941d.Row748.closed

end E1052Session941d.Row748Literal
