# Edge-averaged residue-mass obstruction for complete attained bipartite palettes

Classification: RESEARCH_ONLY. Exact balanced Erdős 661 remains open.

## General theorem

Let A,B be disjoint nonempty finite subsets of the Eisenstein lattice, of sizes m,N respectively, with m≤N. The norm is Q(x,y)=x²−xy+y². Let K be the number of distinct attained positive squared mixed distances. For each selected split prime p assume an exclusive strip mask with local sets U_p,V_p of the same width q_p; occupied residues have exactly one coordinate in its designated set. Define b_p=2 min(q_p,p−q_p)−1, S_J=Σ_{p∈J} log p, and for each pin a and attained nonzero-mod-p label L let r_p(a,L) count eligible residues on the local conic. The previous weighted-frontier proof gives 1≤r_p≤b_p.

For each mixed edge (a,b), put L=Q(a−b) and let B(L) be the split-prime part of L. Define
  E = (1/(mN)) Σ_{a,b} log B(L),
  W_p = (1/(mN)) Σ_{a,b:p∤L} 1/r_p(a,L).
Then for EVERY integer K0≥K,
  Σ_p log p * max(0, W_p−K0/N) ≤ E/4 + (K0/N) log(1+N/K0).            (1)

The sum runs over all selected primes. The W_p can be computed from local residue histograms only: for each pin, count opposite residues on each nonzero modular conic, and divide that count by the number of eligible local conic residues. No exact scalar-distance equality is assumed in calculating W_p. A coarser version replaces W_p by (1−Z_p/(mN))/b_p, where Z_p is the number of actual mixed edges divisible by p. Z_p itself is exactly the row dot product plus column dot product minus joint-residue dot product in the two split coordinates, by inclusion-exclusion. Also E≤log(T/(mN)) with T=Σ L by Jensen and B(L)≤L. T is available without enumeration via the quadratic first/second moment identity. In particular if all physical points lie in the norm disk R, then E≤log(4R²).

Proof: at a pin, a label L has k≥1 targets. For any subset J of selected primes the inherited valuation-sensitive circle certificate gives
  k[Σ_{p∈J,p∤L} (log p)/r_p(a,L) − (log B(L))/4] ≤ Σ_{p∈J,p∤L} log p + log k.
Indeed the complex Vandermonde bound on k points on the circle is k^k L^{k(k−1)/2}; nondividing equal residues supply p², split valuations on L cost at most s floor(k²/4) at p^s, and inert/ramified factors cancel. This yields the displayed logarithmic inequality by the balanced-bucket lower bound 2f(k,r)≥k²/r−k. Sum over actual pin-label fibers, noting that multiplying a quantity by k equals summing it over those k actual edges. Each pin has at most K labels, so the first sum on the right is at most K0 S_J per pin. Pad its fiber sizes with zeros to K0 entries. Since log k≤log(1+k) for k≥1 and log(1+0)=0, concavity of log gives Σ log k ≤ K0 log(1+N/K0). Divide by mN and subtract (K0/N) S_J. This inequality holds for every J. Choose exactly those p with W_p>K0/N to obtain (1). This choice is a proof step, not an assumption of prime independence. The same argument applies with the colors exchanged (denominator the target-color size).

This is stronger than using only worst-case deleted prime mass or the largest distance to control the average, but is not necessarily stronger than all previous pointwise/packing certificates. The complete palette K enters only via the proposed upper bound K0; (1) is a necessary condition, not a construction. It is valid also for unequal fixed positive proportions.

## Uniform corollary

For a fixed subset J, write A0=Σ_{p∈J} log(p)/b_p, S=Σ_{p∈J}log p, and
  W=Σ_{p∈J} log(p)(1−Z_p/(mN))/b_p − E/4.
If W>0, taking K0=K in the pre-positive-part inequality gives
  K≥ N W / (S+log(1+N)).
If W≥A0/2>0 and A0≥log(1+N), then K≥ N/(4(S/A0)), since S≥A0. Thus for harmonic effective width S/A0≤C sqrt(log N) under these hypotheses, K≥N/(4C sqrt(log N)), with constant independent of smaller color. In particular this obstructs the accuracy-dependent epsilon/H criterion inside the stated family. This is not a proof for unrestricted lattice masks.

## Affine singleton strips beyond the ideal norm period

Set q_p=1, allowing arbitrary offsets independently for the two projections and each selected prime. Tags indicate which projection matches its designated singleton. A mixed difference is divisible in norm by p if and only if the two tags agree: if tags agree, one difference coordinate is zero; if tags disagree, exclusivity forces both differences nonzero. If α_p and β_p are the fractions of the two colors of first tag, then W_p=θ_p=α_p(1−β_p)+(1−α_p)β_p, because r_p=1 whenever the edge label is nonzero modulo p. This requires neither a common physical center nor any assumption about the correlation of different tags.

Writing P=∏p, S=log P, if Σ θ_p log p≥S/2 and log(4R²)≤(2−δ)S for some δ>0, then W≥δS/4. The uniform corollary (before its A0/2 specialization) gives
  K≥ δ N S / [4(S+log(1+N))].
Hence if log(1+N)≤C S, then K≥δ N/[4(1+C)] uniformly in m. The mismatch hypothesis holds in particular if every selected prime has exactly half of each color in each orientation, or more generally whenever (2α_p−1)(2β_p−1)≤0 for every p. This permits 4R² up to P^(2−δ), extending this averaging argument beyond the ideal-period threshold 4R²<P from the earlier singleton packing theorem. It is not asserted to dominate other orientation-product obstructions in all their regimes.

For balanced equal-tag quotas and a candidate K0=k≤n/2, the fixed-subset inequality with E≤log D, D=4R², gives an entirely integer impossibility test:
  P^(2n−4k) k^(4k) > D^n (n+k)^(4k).                              (2)
Every excluded k is an excluded upper bound on the COMPLETE palette. All operands are positive integers; the equivalence follows by multiplying the strict log inequality by 4n and exponentiating. No reliance on a floating log comparison.

## Exact experiments

coverage-search.js selects physical points in exclusive wide strips from three pools and three balanced sizes, fixes the chosen offsets, and compares equal-size radial masks, pure palette optimization, and a joint objective K−12*(number of edges divisible by at least two selected primes)/n. This is a heuristic search, not global optimization. The primary and separate quadratic-form replays count all 18,144 mixed edges across 27 configurations. All 27 are primitive and below the ideal norm-period radius; 26 have every selected prime active. Seven of nine weighted runs increase multi-prime-edge incidence versus the matched initial radial mask, and all nine lower the radial palette; the weighted objective need not improve both quantities versus the pure palette search.

average-certificate.js checks 2,592 candidate inequalities with rigorous fixed-point integer logarithm enclosures, using the exact range reduction and 22-term atanh series. All candidate tests are strictly negative, no uncertain signs, so none excludes even a proposed K0=1 in these wide-strip cases. There are four strictly positive coarse-width denominators when using actual split-log mass and nineteen using pin-specific local conic mass, compared with zero using only the second-moment log. Those denominator improvements alone are not nontrivial integer palette lower bounds. The tail bound is 2t^45/[45(1−t²)] after the first 22 terms and t=(u−1)/(u+1)∈[0,1/3] for u∈[1,2]; lower floors and upper ceilings at scale 10^18 preserve rigorous signs. 84,564 local nonzero-residue scopes checked; all actual incidence totals reconciled.

affine-singleton.js constructs all 16 orientation words for each of two separated prime pools, with identical quotas per word in both colors, using reduced affine CRT lattices of index P. Both zero and arbitrary nonzero offsets tested. Every physical point is rechecked in both projections, every complete mixed edge counted, and every selected prime is active. The 12 configurations (n=16,32,64) are primitive; all have P<4R²<P², i.e. above the ideal norm period but below the full scalar CRT period. The 224 exact candidate tests (2) and exact squaring check of the previous packing floor give a strict integer improvement over that particular bound in all twelve cases. In the n=64 shifted witness with P=1259713, R²=7981807, the old packing lower bound is 2 and the new exact lower bound is 11. Its actual complete palette has 2715 labels; the bound is not the actual palette. Both original and optimized masks retain half-tag quotas; seven of twelve searches strictly reduce their matched initial complete palette.

All finite cases use finitely many selected primes, not growing weighted mass. The new singleton argument extends the averaged obstruction in an explicit regime, not a positive solution. These finite constructions are substantially worse than compact grid-scale controls and do not certify the epsilon/H asymptotic saving. No official root acceptance.
