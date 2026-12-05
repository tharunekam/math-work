# Erdős 107 finite subcase R2.H1

The kernel interface is `W138Bridge.semanticToH1`. It takes a solver for a packet-consistent coloring of increasing triples of `Fin 16`. The solver receives the seven signs in the order shown in the Lean theorem and returns `W40Coloring.Outcome g`.

The target is H1 in the canonical reduction at upstream commit `10f4dc99410f69749c44cd8df1e0dfe4e1c004a5`, Git blob `3462c696acc98632d11eea31cf014a0d1b1068fb`. The fragment combines with that reduction import and the W40Coloring definitions. It uses the finite-set conversion proved in W93's `bridge/SemanticToH3.lean`, Git blob `a908103c64544e4950579f735ec8f1079c374d1a` on math-work. The closed W93 submission carrying that conversion was checked in run 47490213537. This fragment changes the target, solver's seven pin values, and hypothesis destructuring.

Packet propagation turns matching consecutive triples into a full monochromatic set of size five or six, contradicting the corresponding canonical hypothesis. The remaining solver outcomes directly construct joined sets of sizes (4,4) and (5,3), respectively. Their common endpoints and intervals are explicit. Interiors may overlap. The positive hypothesis that a false 5-set exists is available in H1 and the proof may discard it.

The alternative R1 in this subtree has the same five base signs but partitions by the signs of (3,4,5) and (7,9,10). Concluding R2.H1 from its four branches would require all four proofs or extra implications. Reversing vertex order and swapping colors matches the central packet of W93's different case, but the false 5-set required here then becomes a forbidden true 5-set in that case.

The conditional conversion and the finite certificate have separate roles. The full closed submission requires a proof of the semantic solver premise for these seven pins.
