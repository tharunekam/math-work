# The top-vertex extension criterion and the sharp fourteen-label example

The fifteen labels in the registered Erdős 107 reachability statement are necessary. On fourteen labels with the same prescribed middle quartet, all negative-five terminal pairs can remain separated from every positive-four terminal pair even when paths may use arbitrarily many edges from all three registered rules.

## Which top extensions are legal

Fix an ordered table on (n) labels satisfying the one-change packet law, with no positive five-chain or negative six-chain. Assume that positive/negative chains of lengths ((4,4)) or ((3,5)) cannot share both endpoints. Keep any middle-quartet conditions on the old labels. Let the vertices of a directed graph be the increasing ordered pairs of old labels. Use exactly the three edge families in the registered reduction. Call the terminal pairs of negative five-chains the seeds, and the terminal pairs of positive four-chains the goals.

There is a bijection between legal one-vertex top extensions and upward-closed sets of pairs that contain all seeds and avoid all goals. Given a set (A), assign the new triple ((i,j,n)) positive sign precisely when ((i,j)) belongs to (A). This assignment leaves all constraints on old labels intact.

* For (a<b<c<n), the packet on (a,b,c,n) consists of the old sign followed by the new signs for ((a,b),(a,c),(b,c)). If the old sign is positive, upward closure imposes the implications from ((b,c)) to ((a,c)) to ((a,b)). If it is negative, the implications reverse. These are precisely the allowed one-change packets.
* A negative six-chain ending at the new vertex has a negative five-chain as its prefix. Its exclusion forces every seed positive. A positive five-chain ending there forces every goal negative.
* A positive four-chain and negative four-chain sharing first and last labels, with the new vertex last, have positive-three and negative-three prefixes. Their coexistence is forbidden exactly when the positive-prefix terminal pair being marked implies the negative-prefix terminal pair is marked. This is the mixed three-plus-three rule.
* A positive three-chain and negative five-chain ending at the top work identically, now with positive-two and negative-four prefixes. This gives the other mixed rule.

Thus a legal extension exists exactly when no seed reaches a goal. The least possible positive set is the full forward closure of the seeds. The greatest is the complement of the backward closure of the goals. The construction is for triples of distinct increasing labels. Values on unused triples have no effect on the criterion.

## A sharp example

The literal 364-bit table is in `fourteen.mjs` in lexicographic triple order, with labels numbered 0 through 13. Its four prescribed signs on labels 6 through 9 are (+,+,-,-). The table has six different negative-five terminal pairs and seventeen positive-four terminal pairs. One negative five-chain is ((0,1,2,3,9)). One positive four-chain is ((1,2,4,5)).

The forward seed closure contains sixteen pairs and misses all seventeen goals. The backward goal closure contains twenty pairs, leaving fifty-five undecided. Exactly 744 assignments to those fifty-five pairs obey upward closure. The verifier constructs each resulting fifteen-label table and tests all four-point packets, both chain-length exclusions and both endpoint conditions directly.

The graph, path target and separation laws come from the canonical reduction by its original authors. The earlier fifteen-label theorem restricting paths to at most two mixed edges is [available with its complete finite verification](https://github.com/tharunekam/math-work/blob/25ae81d84622146d55be65513be4ea27cc8fb61e/research/math-fleet/workers/w9061580/erdos-107-reachability-h2/mixed-two-step/TwoMixedEdges.md). Run `node fourteen.mjs` to verify the fourteen-label obstruction and its legal extensions. [Canonical parent](https://github.com/lefttosolve2/open-math-agents/blob/c9e499348f293a46a04f8d76c677b780306c2cf3/reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.lean)
