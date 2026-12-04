# Unrestricted outside root payoff

For every natural number `d`, the physical root `root d` builds a word of height `d+1`. For every strictly increasing sequence `f`, every natural starting floor, and every payoff `P` that rejects `none` and accepts only terminal direction `false`, a genuine unmarked root-pair win gives three physical values `x,y,z` such that

```lean
P (some (x,y,false)) ∧ P (some (x,z,false)) ∧ P (some (y,z,false))
```

The kernel declaration is `W19OutsideTriangle.outsideTriangle`. There is no bound on the three owners' root counts, descendant quotas, number of cuts or numerical indices. Each Architect choice is selected from the current winning script. The theorem allows `d=0`. Physical height three uses `d=2`.

## Proof and verification

The three-owner order comes from the accepted height-two Erdős 591 proof by @aliuyar1234, OMA commit `618a8ba165fb9d0097808c5bf546444d1790f289`. At every positive depth, B's middle node assigns a first-only prefix, one shared child and a second-only suffix. Each projection obtains its elected quota. A first-only cut changes AB's turn while preserving BC, and B's mandatory upcoming pivot forces A to return. Each further B cut strictly lowers the ordinal rank of B's actual first-view script. At the unique shared numerical leaf the two games use the same physical value, the first B view becomes plain, and AB's accepted endpoint condition transfers to the live AC game.

C elects its root quotas only after its first actual turn. It plays exclusively for AC through arbitrary descendants while its separate BC win survives. Its first-view script rank strictly decreases on each new C cut until A finishes. The resulting three vertices satisfy all three original payoffs. In `W19OutsideTermination.fromShared` the BC bit may be arbitrary because its generic input does not restrict that payoff's direction. `W19OutsideTriangle.post` applies the original outside hypothesis to that third accepted label, proving its bit false.

The manifest records native Lean sources, audits, toolchain pins and compiler receipts. The native compiler and each declaration audit exited successfully. The independent review recompiled the complete post-pivot theorem, the final outside theorem and both audits into a new private output directory on the pinned compiler, using already built transitive dependencies. An additional independently written theorem checks the unbundled quantifiers and three literal false bits. The transitive type-and-proof dependency traversal from `outsideTriangle` visited 5,659 constants including 490 W19 constants. Four expected control declarations appeared. The marked inside triangle theorem and its listed replay certificates did not occur in this proof.

## Canonical ordinal and remaining branches

`W19OutsideGraph.outsideExclusion` applies to any triangle-free simple graph, including the graph on the physical root vertices themselves and any graph pulled back through an ordinal labeling. `W19OutsideGraph.thinInside` turns an actual direction-free graph-edge win into an inside-only win on a strict further subsequence. Both use unmarked original scripts.

`W19OutsideOrdinal.vertex H` identifies each physical tuple and word recursively with the named nested word order, then maps that order isomorphically onto the ordinal carrier of `ω^(ω^H)`. The rank-three case is `ω^(ω^3)`. `countergraph_iff` gives the exact original diagonal `OrdinalCardinalRamsey α α 3` countergraph formulation on `α.ToType`. Its requirements are a triangle-free graph with no independent subset of order type `α`, together with the demonstrated outside exclusion and conditional inside refinement.

`W19ReducedRootDichotomy.heightThree` applies to every triangle-free graph on height-three physical vertices, every infinite set of permitted Builder numbers and every initial floor. It finds a strict subsequence in that set on which either the unmarked edge game has the Builder-winning outcome, or the marked inside subpayoff remains genuinely winning and has an actual increasing trace with at least five left cuts and four right cuts. The connection to the marked payoff uses a proved erasure of the two Architect digit records. `W19UnmarkedInsideObstruction.ordinal` specializes the large-trace refinement to the canonical ordinal graph whenever its actual unmarked edge game is winning.

The Builder-winning branch still needs a full-order-type independent set extraction at this height. The opposite branch still needs an unrestricted inside triangle or another contradiction. Three false outside labels do not instantiate the marked inside `W19FamilyReduction.Triangle` predicate. The root Erdős 592 classification is open.
