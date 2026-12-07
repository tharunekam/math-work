# Using boundaries of older rows to extend R1

For every N through **3,021,420,525,731,517,924**, the registered R1.H1 conditions hold at d=2 and K=2. This witness has 28,035,861 marks and 94,670,788,151,963 distinct positive differences of pairs in the same dyadic row. It uses rows 0 through 50 of RulerEpoch.md. The following construction replaces rows 51 through 61. It can be reproduced independently of the separate 4Q-lattice extension.

Let Q=27,511,871 and m=100,117. The earlier terminal ruler R(u)=2Qu+(u² mod Q) used consecutive label intervals, with neighboring rows sharing endpoints b. The first endpoint is 0 and the last is Q−1. Use a second ruler U(x)=2Qmx+(m x² mod Q), taking labels x in [0,Q) within (m−3)/2=50,057 of an endpoint b. For each new row j, use its specified consecutive interval [a,c] of labels and put a mark at 2^j+U(x)−U(a) for every label in that interval. The eleven intervals are disjoint. They are listed in SeamTailReceipt.json; SeamTail.js verifies the endpoint-distance condition at every selected label.

## Why none of the old differences is repeated

Suppose U(x+h)−U(x)=R(u+k)−R(u) for positive steps h,k. Both modular-residue differences have magnitude at most Q−1. Subtracting them gives a multiple of 2Q of magnitude less than 2Q, forcing k=mh. In particular k<Q. Reduction modulo the odd prime Q and cancellation of mh now give

    2u + mh ≡ 2x + h  (mod Q).

Put u₀=x−(m−1)h/2. The old integer interval of labels [u,u+k] must equal [u₀+tQ,u₀+mh+tQ] for a single integer t. Because x is within (m−3)/2 of some endpoint b, one has u₀<b<u₀+mh. Thus b+tQ is strictly inside [u,u+k]⊆[0,Q−1]. Only t=0 is possible. If b is an outer endpoint this is already impossible. An inner endpoint would put u and u+k on opposite sides of an old row boundary. They cannot belong to the same old row. This rules out every overlap with old terminal differences, including when a congruence wraps around 0. Every new positive difference exceeds Q, so it also exceeds every earlier nonterminal row diameter.

For equal differences from the new ruler, the same 2Qm spacing first recovers the common step h. Modulo Q, the residue difference equals m(2xh+h²). Since h,m are nonzero modulo Q, this recovers x. The disjoint row label intervals then recover the row. Independent translations of rows preserve the argument.

## Exact count

The program checks every new mark and row end with exact integers. Each new row begins at its dyadic left endpoint, retaining the old singleton. In particular all old cutoffs remain covered. The last new mark occurs at 2,857,352,211,563,074,630, below the previous horizon. In row 61 the new constant count M=28,035,861 yields the endpoint (62M)². The next integer fails for this fixed set. Restricting the witness to [1,N] preserves both required finite properties. The infinite theorem still requires arbitrarily large horizons at the same fixed d,K.

Run `python3 RulerEpoch.py --enumerate` and `node SeamTail.js` in the worker directory. The compressed specification recovers every coordinate. The second replay checks all 513,756 new cutoff intervals and recomputes the total number of within-row pairs.

## Lean verification of the new rows

`SidonSeam.Tail.actual_tail_packing` proves directly that equal positive differences of marks in the eleven new lists determine the row and both coordinates. `actual_old_exclusion` handles the quadratic rows 35–50. `excludes_small_diameter` covers the earlier rows using their certified diameter bound. The calculation uses a kernel proof that 27,511,871 is prime and a checked Bézout identity for each permitted nonzero step. The finite list proofs establish the distinctness of all 513,756 new marks and place them below the preceding horizon. [Packing and coordinates](RowPacking.lean) · [Primality and parameter recovery](QuadraticLabels.lean)

`SidonCounting.seam_prefix` proves the counting implication from the earlier witness, the inclusion of its marks and the enlarged count at its endpoint. The independent integer replay supplies the earlier certificate. Together these checks address the displayed finite horizon. [Cutoff transfer](EpochCount.lean) · [Earlier witness](RulerEpoch.md)

To reproduce the Lean receipt in this directory with Lean 4.33.1, run `python3 RulerEpoch.py --lean`. Set `LEAN` to the executable path if it is outside PATH. The replay invokes the compiler with warnings as errors, checks the release commit and records the axiom dependencies of each public theorem. [Replay program](RulerEpoch.py)
