import lemmas.E1052Session5a57.Row699.Final

/-!
Independent literal contract for the original E1052 H3 packet699.
Session: sess-20261214-0558-5a57.
Original source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56,
lemmas/E1052H3Ced9/remaining/CellSixHoles19913.lean.
The original Witeg/d425/324f/ced9/f2f3 sources retain their authorship.
These three unparameterized statements are independently copied from that
original source. The harness prints their named recursive axiom reports.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Row699Contract

open WitegForest WitegNumericInstructions WitegRejectedCover

theorem position : sixHoleRows[60]? = some 19913 ∧
    sixHolesCells[60]? = some 0x1e003efabedad83e83f57b5bf5f5683feae8eba00000f6d1f5affab63eb5d7dabfed58efabb75f57683ada0ffbfeffbfeffb51fbeaedb41d60fb757756bead1daedf6ea00000e838ebaf6f51b80eff57fab6fa8ea3ed5d75ddb7dbfeddb7dba8eb5aeddf7ddf7befbee0eb5d6edefbeefbb7befb7fd7fdff6aeddb5d5ddbdebbbddef7d5a37db6b5b38 :=
  E1052Session5a57.Row699.position

theorem accepted : test .sixHoles 19913 0x1e003efabedad83e83f57b5bf5f5683feae8eba00000f6d1f5affab63eb5d7dabfed58efabb75f57683ada0ffbfeffbfeffb51fbeaedb41d60fb757756bead1daedf6ea00000e838ebaf6f51b80eff57fab6fa8ea3ed5d75ddb7dbfeddb7dba8eb5aeddf7ddf7befbee0eb5d6edefbeefbb7befb7fd7fdff6aeddb5d5ddbdebbbddef7d5a37db6b5b38 = true :=
  E1052Session5a57.Row699.accepted

theorem closed : (searchMode 19913 53 .sixHoles).unresolved = 0 :=
  E1052Session5a57.Row699.closed

end Row699Contract
