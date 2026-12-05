# Rank twelve closed enumeration

The deterministic generator at 9c8e300d6db46b5ee19f260e741fc09bb3abc6ed emits 1,605 Lean modules in 32 lanes with the following arguments.

```sh
node emit_unique_frontier.mjs rank12-closed-280 CertifiedClosedTwelve 667 1331 0,4,7,27,32,93,137,212,355,500,667,864 280 1800
```

At this checkpoint the pinned kernel has rejected every twelve-term completion at score ≤667/1331 of the prefix [0,2,12,15]. It proved the terminal declaration `Erdos41.CertifiedClosedTwelveProof.off_0_2_12_15`, with full axiom outputs and object hashes for all four prerequisite modules. This subtree contains 6,841 states, with counts 1, 18, 203, 1,426, 3,322, 1,749, 122, 0 and 0 at depths four through twelve. The remaining search contains other prefixes that still need kernel replay. The entire native reference has 2,736,691 states and exactly one completion from the zero root.
