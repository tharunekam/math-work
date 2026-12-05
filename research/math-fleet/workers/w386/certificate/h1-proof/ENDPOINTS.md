# H1 inner-sign certificates

The registered H1 has central triple colors 678 and 789 true, neighboring colors 567 and 8,9,10 false, and outer colors 234 and 11,12,13 false. Its source is Git blob 6ee7e934cee53abdc36a93a639a413d5b4a1d15b. An inner pair uses 4,6,8 and its reflected triple 7,9,11.

The theorem W386H1TT.endpoint proves the geometric outcome for the true/true inner pair. It needs the two central truths and the two outer falsities. Inspection of the proof removed both neighboring-color assumptions. The input is a coloring of actual increasing triples, with the packet condition; the conclusion is one of the four geometric outcomes in W40Coloring.Outcome. The derivation uses 532 source clauses and 180 learned clauses, checked as 2,336 ordinary Boolean implications. Lean 4.33.1 compiled the full module in 29.42 seconds and freshly imported the result with the standard logical axioms recorded in TT-native.json.

The proof generator only chooses the order of elementary arguments. Each generated source premise applies W40Rules.clause_sound to a valid geometric rule. Each subsequent propagation receives the opposite value of every other literal in its clause. The Lean kernel checks the resulting proof terms independently of the SAT solver and of the generator.

For a local rebuild, put the compiled FiniteRules module on LEAN_PATH, compile EndpointBase.lean, compile W386H1TT.lean, and import W386H1TTAudit.lean. The input core and both generator scripts are included. The canonical child still has further sign cases. No registered solution is asserted by this subcase.

The false/true inner cell has also been proved by direct geometric resolution, using 1,768 source clauses, 1,133 learned clauses and 22,874 unit implications. A sequence of nineteen native modules rebuilt successfully. Reflection gives the true/false cell. W386EndpointSymmetry.either_inner and W386EndpointSymmetry.both_false combine all three cells and require only the two central truths and the two outer falsities. In any packet coloring without an outcome, the colors of both inner triples must be false. This formally reduces the four inner cases to a single false/false case.
