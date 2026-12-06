# Higher tail shifts in the matching construction

For each of the 46 target counts in matching-higher-tails.mjs, and every larger total c, there is an exact c-coloring of the countably infinite complete graph for which every infinite induced complete subgraph avoids the target. The first targets are 810, 889, 890 and 891.

## The gap at a specified order

Use the four anchor roles and the tail construction from 731-research.md. Every selected s-anchor graph has T(s)−2E internal colors, where E is the number of fully contained identification cells. Fix an even probe order S and a verified cell upper bound B at that order. Every internal count k of the same parity as T(S), strictly between T(S−2) and T(S)−2B, is absent. Subsets of at most S−2 anchors are too small, the order S−1 palette has the opposite parity, and every greater subset contains an order-S subset with strictly more than k colors. If h is 3, 4 or 5, identifying the four anchor roles into h−1 nonempty color groups excludes m=k+h whenever all partial-shift triangular tests succeed.

Each direction is used in at most one layer. A pair of selected labels sharing a selected row or a column therefore consumes one of the at most T(t) label pairs when t labels survive. This applies after arbitrary deletions or disjoint unions. For orders 42–50 the verifier imports the pre-existing conflict-packing proof and checks that every footprint at the abstract optimum fails. For 52–72 the abstract maximum already suffices. These bounds concern the combinatorial projection and collision axioms; they do not require a field-characteristic argument. The five audited nine-by-nine components therefore qualify as well as the prime-field components.

The 731 four-role lemma also handles padding and selection across different components. Every identification requires one vertex of each role, so an induced set with missing attachment colors has no full cell. Its ordinary palette is then triangular plus the number of represented attachment colors and the tail baseline. The verifier checks all permitted offsets for each profile.

## Total coverage and reproduction

The previously certified higher-capacity.mjs realizes all internal counts beyond its cutoff, plus precisely the enumerated available totals below the cutoff. It has 3,369 missing possible totals from 347 up to 22,159 in its conservative table. Read the exceptional totals greater than the excluded internal count and add the selected h. The program regenerates the three homogeneous phases and checks for exact equality between these required totals and their actual witnesses. It verifies every literal finite edge color and every prefix palette. Equal class sizes permit one prefix per cardinality vector. The same graph may certify multiple targets, so the verifier checks all of its prescribed targets together.

In the 46 target rows there are 131,372 required pairs. The 20,310 distinct finite graphs use 436,380,789 literal finite edges and require 115,193,691 literal palette checks. Counting a graph again for each assigned target gives 1,940,795,240 edges and 522,731,088 palettes. The greatest witness has 434 anchors. The independently reconstructed sorted report digest is a8748616c2a45cfeb537015ebfcf72c7378a37cd051b56abe46ffa4e5554daf1.

Run `node matching-higher-tails.mjs` in this directory. The numerical report preserves per-target phases and source-witness hashes. The research uses the prior matching and bin constructions and credits ordinarybob for the original homogeneous-template approach. It carries mathematical and executable evidence. Native Lean verification is pending.

## Published antecedents

Stacey and Weidl proved that for each fixed m≥3 some cutoff C(m) suffices. Ranđelović's Section 3 credits their Theorem 3 and Lemma 4, and explicitly colors two opposite pairs on each chosen four-set so that one full support removes two colors. His Lemma 8 uses a random linear four-uniform family with a local density bound. These results supply the earlier paired-loss and parity method. The finite incidence models, flexible anchor-role shifts, and executable target certificates in this research record are specific applications and refinements. [Stacey and Weidl, 1999](https://www.sciencedirect.com/science/article/pii/S009589569891855X) · [Ranđelović, Section 3](https://arxiv.org/html/2512.04233v1#S3)
