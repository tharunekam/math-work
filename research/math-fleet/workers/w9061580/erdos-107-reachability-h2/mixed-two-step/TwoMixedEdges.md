# Two mixed edges suffice for the Erdős 107 reachability step

For every 15-label orientation satisfying the registered H2 hypotheses, a terminal pair of a negative five-chain reaches a terminal pair of a positive four-chain in **at most two edges**. Both edges may be chosen from the two common-start mixed-chain rules. There are tables for which the shortest path has length two even when the packet edges are available. The first literal example below requires both mixed rules, even with unrestricted path length and all packet edges available.

The registered statement and its three edge families are due to the authors of the canonical reduction, whose Git blob is `d059dd3b395b1106ce8620566f0614a5247c4f27`. The ordinary reachability implication through sixteen labels follows from Szekeres and Peters' signature theorem. The consecutive-sign partition and short-chain states follow the computational approach credited in the parent certificate to Heule and Scheucher. This calculation studies the minimum path length and the edge rules on the original fifteen labels. [Registered H2](https://lefttosolve.com/p/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2) · [Parent certificate](https://github.com/tharunekam/math-work/commit/2d45c8d2546aa17104724c904ee6c1544de3203b)

## Finite implication

Write `U(a,c,d)` and `V(a,c,d)` for the existence of a positive or negative four-chain starting at a and ending at c,d. Write `Z(a,d,e)` for a negative five-chain starting at a and ending at d,e, and `M(a,d)` for any positive four-chain with endpoints a,d. The packet, start, extension, sign and exclusion clauses use the same meanings and signs as the parent sixteen-label formula, on labels 0 through 14.

For each ordered pair b,c, assign `reached(i,b,c)` the truth value of reachability from a negative-five terminal pair using at most i mixed edges. Here i is 0, 1 or 2. The seed clauses follow from the definition. The output clauses follow from the assumption that no destination is reached in two steps. The inclusion of each layer in the next accounts for shorter paths.

For each stage i less than two and each label a, one flag records that a reached pair b,c completes a positive triple a,b,c. That flag forces the endpoints of every negative triple starting at a into layer i+1. A second flag records that some pair starting at a is reached. It forces into layer i+1 the terminal pair of every negative four-chain starting at a. These are precisely the implications required by the two mixed rules. A table violating the asserted depth bound would satisfy every emitted clause with the assignments just described.

There are thirteen adjacent turn signs. Three consecutive positive signs give a forbidden positive five-chain. Four consecutive negative signs give a forbidden negative six-chain. The fixed central quartet prescribes bits 6 and 7. Exactly 570 of the 8,192 masks pass these filters. For each mask the script regenerates the 1,918-variable, 23,733-clause formula, then checks every learned clause by reverse unit propagation in the independently written parent checker.

The independent check verified all 570 empty clauses. The traces contain 1,929,183 learned literal occurrences and required 67,612,958 unit propagations. Across the cases the solver used 131,986 conflicts and 167,553 decisions. The largest case was adjacent mask 5461 with 3,512 conflicts.

## Sharpness

The first table in `examples.mjs` satisfies all the original H2 hypotheses and has positive-four and negative-five terminal pairs at distance exactly two. From a negative five-chain (1,2,4,5,13), the two-plus-four rule takes (5,13) to (11,12). The three-plus-three rule takes it to (10,14), the terminal pair of (8,9,10,14). Removing either mixed family leaves every positive-four terminal pair unreachable even if packet edges and arbitrarily many steps are allowed.

For the second table, a shortest mixed path from the negative chain (3,4,5,7,9) passes through (12,13) to the terminal pair (10,14). The first edge uses the two-chain (7,9) and the negative four-chain (7,11,12,13). The second uses the positive triple (4,12,13) and negative triple (4,10,14). The checker enumerates every subset of up to six labels, reconstructs the actual edges and performs breadth-first search from all seeds.

## Replay

Run `node examples.mjs` for both literal orientation tables and `node verify.mjs` for all 570 refutations. The latter accepts optional start and end indices for a half-open subrange. The per-case ledger records each adjacent mask, conflict and decision counts, the number of learned literal occurrences and the number of independent unit propagations. The Lean semantic bridge and original hosted checks are tracked separately.
