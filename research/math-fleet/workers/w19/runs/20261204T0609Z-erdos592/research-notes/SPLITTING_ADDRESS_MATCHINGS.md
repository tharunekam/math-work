# Physical continuations of a splitting Builder address

Assume a winning marked inside graph game on a strictly increasing numerical clock and the absence of any winning fixed pair of records after thinning. There exists one actual splitting Builder address and a common subsequence with the following properties.

Every child indexed by n at or above the address threshold has a winning record pair c(n). Its records are distinct from all earlier pairs and increase under the established two-sided Higman order. The full physical pair trace reaches the same address through the exact chronological event prefix, then uses the prescribed numerical Builder move. Every subsequent numerical Builder can be required to belong to any further chosen subsequence of the common clock. Architect events remain part of the chronological history.

Let s be the natural encoding of the address. The trace satisfies the original graph adjacency, ends inside and obeys

    weight(c(s)) + (n−s) ≤ 6 · number of left cuts + 2
                           = 6 · number of right cuts + 8.

At any finite collection of supported addresses, a single child index n above every address threshold works simultaneously. The individual physical realizations may all use the same later subsequence. A triangle requires identifying three vertex values across those separate plays.

## A countably infinite matching at one fixed child

Let L be the number of numerical Builder moves strictly before the chosen move. For every child with `weight(c(s)) + (n−s) > 6 · L + 14`, its two cut counts both exceed L+1. The physical transcript of each endpoint is a subsequence of the global Builder sequence and has at least as many entries as that owner's cuts. This last step uses the marked-token semantics: every cut follows a physical leaf included in the actual endpoint.

Fix any finite list of forbidden vertices. Choose the remaining clock above every coordinate occurring in those vertices. Only L+1 numerical choices in the full trace precede that fresh suffix, including the fixed child move. Each endpoint must then contain a fresh coordinate, so both avoid the forbidden list. Repeating with the list of vertices already used gives countably many pairwise vertex-disjoint genuine graph edges for the same child n, the same complete record pair c(n), and the same physical prefix. The argument works for every sufficiently large n at a single reachable address.

The native endpoint is `W19SplitAddressMatching.no_fixed`. Its premises are a strictly increasing clock, a marked inside win, and the failure of the fixed-record branch. The graph may itself be triangle-free. The existence of a matching alone does not supply shared vertices for a triangle.

## Provenance

The script, weave and labelled-game core, including the two trace-decoding proofs reproduced in the prefix module, originate in the Apache-2.0 accepted Erdős 591 proof by @aliuyar1234, at upstream commit `618a8ba165fb9d0097808c5bf546444d1790f289`. The accompanying manifest pins the native compiler, source and audit inputs, raw results, and each displayed theorem.
