# Prescribed peaks inside a density-one host, with simultaneous global maximality

Fix h≥2, a subset S of the positive integers of asymptotic density one, a finite B_h prefix F⊂S, and any finite forbidden set Z disjoint from F. For every 0<c≤(h²−h+1)^(−1/h) there exists an infinite B_h set A⊂S with F as an initial segment, A∩Z empty, upper limit A(X)/X^(1/h) equal to c and lower limit zero. The same A is **maximal among all B_h subsets of the positive integers**, including enlargements that use points outside S. One may prescribe these limits jointly with any lower logarithmic growth exponent 0<γ≤1/(h²−h+1) when S is the full set of positive integers. For a general density-one host the argument here proves the two critical normalized limits. The h≥3 range improves the numerical endpoint in the revised Wang–Yang preprint arXiv:2611.01871v2, whose abstract states its density-one and maximal variants separately.

## Randomizing the physical support of one near-optimal block

Use the full Bose logarithms modulo V, projective modulus R, scalar digits, and radix B from AllOrderProjectiveRadixExtension.md. First perform its common unit dilation, choosing equidistributed projective coordinates. Translate **all full logarithms** by one common uniform α∈Z/V before recomputing both digits. For each element separately, p∈[0,R) and l∈[0,q−1) are now a uniform pair on the whole rectangle. The joint uniqueness of full h-sums and the projective uniqueness for each equal count below h persist for every value of α. Equidistribution persists since the mod-R translation preserves all Fourier magnitudes; the possible single zero high coordinate is harmless.

The physical support rectangle is the set of distinct integers Bp+T+l, of cardinality V. Put L=BR, choose M=o(q) for the old maximum as before, and note L/V=O_h(1). The expected number of q fresh vertices falling outside S is at most
```
q |[0,L] minus S| / V = o(q).
```
The count estimate also covers any fixed finite forbidden list. Choose a shift with no more than its expectation and discard all offending fresh vertices. Then q−o(q) remain. At heights X=tL with t bounded below the normalized distribution of the remaining row is uniformly unchanged up to o(1). At t→0 the old small-window upper bound persists under deletion; if X<B there is at most a single new vertex. The previous q→∞ construction, with rank thinning to prescribe c, therefore takes place in the chosen host without losing the endpoint.

## A remote gadget that permanently rules out a single vertex

Suppose the current finite B_h set U does not contain y. If U∪{y} already fails B_h no action is needed. Otherwise take a positive integer d>h(max U+y+1), with both y+d and y+2d in S and outside Z. This is always possible with d∈[K E,2K E] for sufficiently large E≥max(U∪{y}) and fixed K>2h+2: among O(E) candidate positive d the two forbidden-host conditions eliminate o(E) choices in total. The map d→y+2d is injective, so no density assertion in individual arithmetic progressions is required.

Adjoining y+d and y+2d to U preserves B_h. In a putative equality split each side into its coefficient of d and its constant part, replacing either new vertex by y when forming the constant part. Both constants are between 0 and h max(U∪{y}), so equality forces the d coefficients and the constants separately equal. By B_h of U∪{y}, the old multisets agree and the two sides use the same number of new vertices. Their d coefficients then fix the count of each of the two new vertices. But adding y afterwards creates the nontrivial pair equality
```
y+(y+2d)=(y+d)+(y+d).
```
Padding yields an h-term collision. This gadget can be installed regardless of whether y itself belongs to the host.

Process one positive integer at each outer stage. If it is present do nothing; if absent permanently exclude it by the preceding rule. Put the gadget's vertices beyond the preceding endpoint, use the new maximum for the next radix block, and choose q sufficiently large. Two new points at each single stage alter the normalized ratio by o(1), because they are placed at heights tending to infinity beyond a preceding full block; the old ratio only decreases between endpoints. Explicitly avoid all Z when choosing blocks/gadgets and keep all future additions larger than max F. Each outside vertex y is eventually processed and remains unaddable, establishing global maximality.

When S is the full host, insert the same gadget immediately after each endpoint E in the proof of PrescribedGrowthAndPeak.md with y≤E (enumerate the positive integers in increasing order). Its largest site is bounded by a fixed multiple of E and its count is at most two. The reference old mass is still n~c E^(1/h); choose the radix parameter with the actual new maximum M=O_h(E) and choose K larger when c is strict. All power comparisons in that proof use only M=O_h(E) and the exact identity B=(h²−h+1)q+h²M+h. The delay remains much larger than E and the gadget, so its bottleneck counts change by at most two. This transfers the joint lower logarithmic growth and the same uniform power bound from the full-host proof.