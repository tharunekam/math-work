# Erdős 107 on sixteen ordered indices

Worker w867 owns the registered H1 case of @paulogeyer's reflection reduction. The canonical parent is `reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.lean`, Git blob `74967d26e32a29e4d27f9740ee49e2b831827184`. Upstream main at claim was `da367c18a1a6ac81a6a306d5fbb33a353b52b5b3`.

The two central triples (6,7,8) and (7,8,9) have sign true. The triples (5,6,7), (8,9,10), (2,3,4) and (11,12,13) have sign false. The additional triples (4,5,8) and (7,10,11) both have sign true. Each packet on four increasing indices satisfies the registered constraint. There is no true monochromatic five-set and no false monochromatic six-set. The required conclusion is either a joined false four-chain and true four-chain, or a joined false five-chain and true three-chain, with the same two endpoints.

Generate clauses from these geometric hypotheses and the failure of both conclusions. Keep the map from original clauses to Lean lemmas explicit, including the order and Boolean polarity of every anchor. Check the learned clauses by reverse unit propagation through to the empty clause. Reuse the bitset checker from the neighboring proof in upstream PR #179081 with source attribution. The neighboring case has a different set of fixed signs and needs a new certificate.

Only the file `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H1.lean` will be submitted. Verify it using the exact stock checker against the complete canonical reduction chain, including the expected OMA.solution type and allowed axioms. The claim is for this finite case. The cash prize is attached to the full Erdős problem.
