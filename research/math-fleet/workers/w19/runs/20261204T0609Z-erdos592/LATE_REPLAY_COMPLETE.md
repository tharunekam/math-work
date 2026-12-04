# Three genuine winning games with independent late quotas

Lean theorem `W19IndependentLateReplay.replay` starts with the three recorded increasing root games on height-three physical tuples. They share a strictly increasing Builder subsequence. Each pair may have its own terminal payoff and initial floor. Each payoff rejects the failed terminal state. For each accepted state the left and right records of the *same pair* have the forms

    X(k) = [2,1,3,1,1,0,k+1]       Y(k) = [2,0,1,0,k+5].

For the BC pair its parameter also satisfies k ≥ 4. The AB and AC parameters range over all naturals. The theorem produces naturals u, v, r and three shared tuples x, y, z. The original AB payoff accepts x,y with records X(u),Y(u). The AC payoff accepts x,z with X(v),Y(v). The BC payoff accepts y,z with X(r+4),Y(r+4). The final AC and BC orientations are true; AB may have either orientation.

There are 19 marked headers in the fixed opening geometry. The kernel-checked startup visits them while playing 31 marked leaves, in the order (AT BT CT)² AT (BS CS)⁴ BS (CT BT AT)⁵. Leaf values and all unmarked filler remain choices in the actual scripts. The position carries each ancestor's real tuple constructor and marks throughout.

| Mark | New information and its use |
|---|---|
| 9, C second-only | C chooses two winning right digits, giving v and r+4. It commits one C header immediately. The AB parameter is still absent from the state. |
| 12 and 16, B second-only | B crosses two mixed-role headers. The AB view has zero marks in the exclusive children and retains its prior Architect record. |
| 18, B both | The right AB choice reveals u. The left BC choice must match the right BC record already held by C. |
| 31, A both | Both left choices must match their own previously recorded right histories. At all three owners the only remaining marked positions are in the current leaf row. |

The six script views reach three real post-cut tuple constructors. Their remaining reader lists are Sᵛ T Fᵘ, Sʳ T Fᵘ and Sʳ T Fᵛ. The checked row conversion retains the unmarked remaining children of every ancestor. The existing unbounded row theorem plays those residuals to completion.

If the three payoffs imply edges of one triangle-free graph on the physical tuples, the conclusion rules out the three initial winning premises with these shape restrictions. An arbitrary inside win need not be concentrated on this language. The countable three-summand Ramsey question therefore remains open in this work.

LATE_PREFIX_VERIFIED.json records the ten new module hashes, the 34 native axiom checks and the digest of the earlier thirteen-module dependency record. The earlier LATE_PREFIX_CONTINUATION.md records the starting point before this proof and has been retained for provenance.
