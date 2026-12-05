# Pinned Lean check of the geometric certificate rules

`PlaneCertificate.lean` proves the common-four-point rule and the forced-intersection-line rule used in the 1,774-clause certificate. The local plane interface assumes closure under global lines, generation by each internal noncollinear triangle, and the absence of fourteen distinct internal points. The proof also takes unique completion of a pair for the four-point rule. Generated membership is defined by intersection of all line-closed regions containing the seed.

In particular, suppose fragments U and V are respectively contained in planes A and B, and all fourteen entries of an injective list belong to the closure of their union. If A and B share three distinct points, those points must be a line. A noncollinear common triple would generate both planes and force their equality, violating their cardinal bound. The theorem accepts a closure proof for the 14 entries. The complete finite enumeration and its raw geometric data remain in the independent JavaScript and Z3 packets.

The official Lean 4.33.1 Linux binary SHA-256 was `e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550`. Source SHA-256 was `dc5f0706f82ac7319fcb2a80211f963c4bfc56b4a9f549f20ae677309b1aed74`. Invocation used `lean -j1 PlaneCertificate.lean` with only the standard distribution. Native exit was zero. The measured wall time was 5.364 s and maximum resident memory was 152,352 KiB.

```text
'W247.PlaneCertificate.commonFour' depends on axioms: [propext, Classical.choice, Quot.sound]
'W247.PlaneCertificate.forcedIntersectionLine' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Fresh native Node and system libz3 runs also reproduced all 1,774 geometry checks, 26,219 search states and `unsat`. In the neighboring 65-direction witness, native Node checked equality of the complete 874-row file with the reconstructed table and confirmed that each of the six identified private pairs occupies opposite physical endpoints.
