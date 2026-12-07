# The least cyclic certificate at cutoff 59

For each of the 17 primes \(p\le59\), choose any translate of the sequence \(0,p,\ldots,(\lfloor111/p\rfloor-1)p\) in the cyclic group of order \(m\). **The least positive \(m\) for which all such families admit pairwise distinct representatives is 75.** The receipt contains an explicit Hall-deficient family at every modulus from 1 to 74. At 75 the complete search covered 102,532 states and all row cardinalities.

Reducing arbitrary integer progressions modulo 75 gives a second exhaustive proof of the unrestricted integer theorem. Lift each selected residue to a point in the row that supplied it. Distinct residues guarantee distinct integer points. At scale 110 the unrestricted six-row counterexample projects to a deficient family for every modulus. Thus 111 is also the smallest scale at which any cyclic group can provide this certificate.

## Exhaustiveness

If a deficient family exists, take one with the fewest rows. Its row-intersection graph is connected because different components have disjoint unions. Write \(k\) for its number of rows. Choose the smallest prime label in the family as the initial row and translate its progression to start at zero. That prime is among the first \(18-k\) primes. The search takes every such seed whose progression occupies at most \(k-1\) sites, using its actual distinct residues even if it wraps or repeats.

From any current union \(U\), every row has a fixed set of step offsets. For each offset and each \(y\in U\), the potential start \(y-\text{offset}\) is counted. Its count equals the size of the intersection between that translate and \(U\). Extensions include every nonseed row meeting \(U\) that adds between one and \(k-1-|U|\) sites. Zero-growth rows are already tested in the support count. Along any spanning tree of a minimum deficient family's rows, these extensions can construct its entire union. The one seed row has already been placed. Extra tentative extensions using the same nonseed label cause no false positives because the final test requires \(k\) distinct supported labels.

A row can still fit inside a final union of size at most \(k-1\) only if some translate adds at most \(k-1-|U|\) sites. The search counts qualifying translates which meet \(U\) and also allows a disjoint translate whenever the row's whole size fits. If fewer than \(k\) labels could possibly fit, the branch can be dropped immediately. Translation and reflection preserve all the tests, so normalized circular gap sequences can be processed once per seed. The search limit throws an error on exhaustion. Every recorded passing case finished.

Run `node cyclic_hall.js 1 75` and compare its output byte for byte with `least-modulus.json`. Replaying a failure requires only the supplied modulus, list of \((p,\text{start})\) pairs, and the occupied set. The quotient calculation is computational. The separate pinned Lean receipts concern the original interval specialization.

## Independent check by completing a single row

The second verifier normalizes the least selected prime's row to start at zero. It considers every superset with exactly \(k-1\) sites. Any smaller deficient union can be padded to this size in the 75-element group. For every seed that could be smallest, the deficit between its size and \(k-1\) is at most four. For each label it precomputes the missing sites of every translate relative to the seed, then tests all subsets of each possible completion. No connectedness or reflection reduction enters this proof.

Run `node independent75.js least-modulus.json` and compare stdout with `independent75.json`. This verifier checks the 74 smaller counterexamples by direct modular arithmetic and tests 4,135,843 completed sets at 75. Both searches independently return the same least modulus.

## Lifting distinct residues in Lean

The pinned Lean 4.33.1 kernel accepted `Erdos711.QuotientMatching.liftRepresentatives`. Given an injective choice of representatives in a quotient, and a point of each original row mapping to its chosen representative, the theorem produces distinct representatives of all the original rows and preserves their quotient values. Its only axiom is `Classical.choice`. The [source](lean/QuotientMatching.lean) and [kernel receipt](lean/quotient-lift-kernel.json) concern this general transfer. The mod-75 Hall hypothesis has separate exhaustive computational certificates.
