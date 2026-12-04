# Final official-statement regression

After the checked wrapper packet, compile `Regression.lean` with `lean -o Regression.olean Regression.lean` in the same pinned environment. The file both type-checks the conditional refutation directly against `type_of% @Erdos963.erdos_963.parts.ii` and proves `Erdos963.f 48 ≤ 5` by using the signed Arévalo 24-point example. This run passed, with the final axiom audit recorded in `axioms.log`. The fixture does not contradict the floor bound at 48. Arévalo's published mathematical example is credited in `Case24.lean` in the wrapper packet.
