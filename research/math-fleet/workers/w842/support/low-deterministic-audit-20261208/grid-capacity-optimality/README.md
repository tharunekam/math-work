# Exact capacity of modular line-partition certificates

Scoped cleanup claim 7abca78953973f774b46c8789e2809fea7887295 (generation 1). Builds on low-modular-grid/README.md at 73285d8267a12671d66f6fc9c3c96eddfc8bbc66 and middle-modular-grid/README.md at b3bb6e6367784f89ed2629e6503f4b90516d9162. Preserve original mathematical constructions of Stacey, Weidl, Ranđelović, @ordinarybob and contributors cited by W842. This is an optimality result within the modular line-label model, not a general Ramsey bound or a new covered target-total pair.

## Theorem

Fix q >= 2, a nonempty set S of k distinct residue slopes (1 <= k <= q), and the vertical partition on (Z/qZ)^2. For a point (x,y), use vertical label x and slope-s label y-s*x mod q. Call a point subset admissible if every pair of distinct points agrees in at most one selected partition.

Put G = max({1} union {gcd(q,s-t): s,t in S, s != t}). Then the exact largest cardinality of an admissible subset is q^2/G. In particular, allowing arbitrary nonrectangular point subsets cannot improve on the rectangular certificate for these slopes.

Proof of upper bound: for two distinct slopes s,t with gcd(q,s-t)=g, the two labels u,v always have u=v mod g. There are q possibilities for u and exactly q/g possibilities for v in that residue class. On an admissible subset the ordered label pair is injective, hence the subset has size <= q^2/g. Take g=G if there are at least two slopes; the singleton case has the trivial ambient size bound. This count does not assume the subset is rectangular.

Proof of attainment: use x in [0,q/G) and arbitrary y in Z/qZ. If two points have equal labels for distinct slopes s,t, then q divides (s-t)(x-x'), so q/gcd(q,s-t) divides x-x'. But |x-x'| < q/G <= q/gcd(q,s-t). Thus x=x', then y=y'. Vertical plus slope agreement also forces equality. The rectangle has q^2/G points and is admissible.

Optimizing over all choices of k slopes, put D=max({d: d divides q, 1 <= d <= max(1,k-1)}). The exact maximum capacity is q^2/D. For k>=2, pigeonhole modulo D forces two of the k slopes to be congruent modulo D, so G>=D. For consecutive slopes 0,...,k-1, every nonzero positive difference is <= k-1 and hence its gcd with q is <= D; equality is attained by the difference D. For k=1 both G and D are 1. This proves optimality even allowing arbitrary slopes and arbitrary subsets. A desired b-point certificate in this model exists exactly when b*D <= q^2. Saturation on every subset of more than q points follows from the original pigeonhole argument in each of the k+1 partitions; give agreeing pairs their unique partition color and give all remaining pairs the vertical color.

## Scope of formalization

PairLabelBound.lean is a candidate for the counting step only: if two Fin q labels share their residue modulo g and their pair is injective, encode the second label by its quotient on division by g, recovering the missing remainder from the first label. The finite cardinal bound follows. This file has not been compiled or kernel-checked; the remaining modular cancellation, saturation, and graph glue are separate.

## Reproduction

Native Python verify.py enumerates every nonempty slope subset for 2 <= q <= 12. It computes the pair-label image literally over the full square, checks all actual rectangular point pair-label sets for injectivity, and compares the best capacity among all slope sets against the divisor formula. It checks 8177 slope sets, 286 full pair images, 114687 rectangle/pair injectivity tests, and 77 optimality values. Exit zero; observed.json is the exact stdout. Git blobs of locally executed source and stdout: 60c80e49edf7e7dbcdfe18dc6d67dd352054bd24 and 922201549f74c9ebf1bf9a2a67292816d358f979. This finite regression corroborates, not substitutes for, the general proof.

A separate connector-side comparison on the 182 pinned middle original projections (blob b1f71517935385d0991112558d67ab2395e7d4ec) found identical minimum square and unrestricted modular-model orders for every row: sum 17486, maximum 167. The new theorem certifies that no smaller modulus with alternative slopes or a nonrectangular point set exists for those fixed anchor and palette parameters in this model. It does not rule out changing those parameters or other coloring constructions. The replay for that comparison is middle-check.mjs. No owner integration, independent review, or upstream filing is claimed.
