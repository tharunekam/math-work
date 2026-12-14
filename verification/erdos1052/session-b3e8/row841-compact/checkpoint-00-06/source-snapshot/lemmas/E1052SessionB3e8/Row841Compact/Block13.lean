import lemmas.E1052SessionB3e8.Row841Compact.Defs

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
theorem block13 : Claims 104 8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

#print axioms block13
end E1052SessionB3e8.Row841Compact
