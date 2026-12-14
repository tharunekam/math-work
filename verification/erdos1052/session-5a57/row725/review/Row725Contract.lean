import lemmas.E1052Session5a57.Row725.Final

/-!
Independent literal contract for the original E1052 H3 packet725.
Session: sess-20261214-0558-5a57.
Original source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56,
lemmas/E1052H3Ced9/remaining/CellSixHoles2957.lean.
The original Witeg/d425/324f/ced9/f2f3 sources retain their authorship.
These three unparameterized statements are independently copied from that
original source. The harness prints their named recursive axiom reports.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Row725Contract

open WitegForest WitegNumericInstructions WitegRejectedCover

theorem position : sixHoleRows[3]? = some 2957 ∧
    sixHolesCells[3]? = some 0xf0001f501defa80eeb7d58da0ef56eb7bddfea03b77deadd75b68efabdbeaeefd07affbfeaeaeefaffb7db5077a3ad75efbea0faf5f7d5f6ddb5f575076bd6d83ed6f46f5f55ff7fdff6ad75bb4006eb7dbad6f463eadebf6eb5bd7d400701c1df57d7fa0eebadda3eaddafa3baddafafadff7fda3a36bf56dafd7fbfffebfffed7df57fffdb7f7f5d7da8dbdbdebbbdf7bead06fb6d6bb5ded37 :=
  E1052Session5a57.Row725.position

theorem accepted : test .sixHoles 2957 0xf0001f501defa80eeb7d58da0ef56eb7bddfea03b77deadd75b68efabdbeaeefd07affbfeaeaeefaffb7db5077a3ad75efbea0faf5f7d5f6ddb5f575076bd6d83ed6f46f5f55ff7fdff6ad75bb4006eb7dbad6f463eadebf6eb5bd7d400701c1df57d7fa0eebadda3eaddafa3baddafafadff7fda3a36bf56dafd7fbfffebfffed7df57fffdb7f7f5d7da8dbdbdebbbdf7bead06fb6d6bb5ded37 = true :=
  E1052Session5a57.Row725.accepted

theorem closed : (searchMode 2957 53 .sixHoles).unresolved = 0 :=
  E1052Session5a57.Row725.closed

end Row725Contract
