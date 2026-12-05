# Fixed-color circumcenter reduction and conditional multiscale budget

Run lts-w32-20261205t105022z. Research only; not the asymptotic root. The aggregate has a separate pending corrected 426-declaration checker; the appended Lean candidate in this directory is not yet kernel checked.

## Exact reduction, no lattice restriction on the other color

Let A be any finite set in the Euclidean plane, n=|A|, and k<n/2 an integer. If B is disjoint and its actual cross palette has at most k values, every b in B lies at the center of a circle through at least three distinct points of A: otherwise each of the at most k distance fibers contains at most two points, contradicting n>2k. Three distinct points on a circle cannot be collinear (intersection of a line and a circle has at most two points). Thus B is contained in C(A), the finite set of circumcenters of the noncollinear triples of A, with A itself removed. The same conclusion holds for any single pin with at most k distances, regardless of the other pins.

For integer A, these centers are rational. If p=(px,py), u=q-p, v=r-p, the unique center b=p+w has
2w·u=|u|², 2w·v=|v|². Set D=2 det(u,v), nonzero. Then w=( (|u|² vy-uy |v|²)/D, (ux |v|²-|u|² vx)/D ). This is exact Cramer's rule, not a bounding-box truncation. If the coordinate ranges of A have width ≤L in both axes, then |D|≤4 L²; the reduced joint denominator divides |D|. The displacement coordinates in the numerator have absolute value at most 4 L³. In particular a rational pin with denominator >4L² cannot see fewer than n/2 distances. This is independent of B's diameter, lattice, translation or scale.

An additional denominator filter: for b=(a/d,c/d) with gcd(a,c,d)=1, if two integer points p,q have equal distance to b, then
d (|p|²-|q|²)=2a(px-qx)+2c(py-qy).
For every odd prime ℓ|d, the functional (a,c) is not zero modulo ℓ, so equality of distances implies equality of the linear projection ax+cy mod ℓ. The number of occupied projection residues is therefore a lower bound for the pinned palette. The same reasoning holds modulo any odd divisor of d (and the functional is primitive at every prime dividing it). This is a necessary condition, not a construction.

## Exact whole-plane opposite-color decision

Enumerate each noncollinear triple, reduce the joint rational circumcenter (X,Y,D) with D>0, and deduplicate. Remove centers in A. For each remaining center b compute the complete rational squared spectrum S_b by evaluating every point in A. Retain |S_b|≤k. Squaring is injective on nonnegative distances. There exists a disjoint B with n points and ≤k cross distances iff there is a subcollection of ≥n distinct retained centers whose union of S_b has ≤k elements. Grouping centers with identical palettes into weighted groups is lossless: selecting all centers of a selected group cannot increase the union, and if more than n are selected, trim. The search chooses groups in a fixed order, discarding extensions whose union exceeds k and branches with fewer than n centers remaining. Both pruning criteria are monotone. This is an exhaustive decision in the entire real plane, for the fixed first color, provided k<n/2. It is not an exhaustive decision over A.

The independent implementation uses BigInt, the translated Cramer formula (instead of the absolute-coordinate equation), exact rational normalization, and memoized closure of palette unions rather than ordered group-subset enumeration. It matches all noncollinear triple counts, distinct center counts, all pinned palette histograms, and all 16 yes/no decisions. Every positive witness was independently recounted over all n² cross pairs. This is an independent computational method by the same worker, not independent human review. The search used exact safe integer assertions in the first implementation. No native-decide or unverified enumeration is represented as a kernel proof.

| Fixed first color | n | Tested k | Candidate pins at k | Decision |
|---|---:|---:|---:|---|
| known16 |16|6,7|9,27|no,yes|
| known18 |18|7,8|13,29|no,yes|
| known64 |64|27,28|96,117|no,yes|
| known100 |100|40,41|145,159|no,yes|
| four distinct two-cluster scales |32 each|15|0 each|no each|
| three separated clusters |24|11|0|no|
| three overlapping-box clusters |24|11|0|no|
| two complete mixed-radius Gaussian shells |64|31|725|no|
| three sparse mixed-radius Gaussian masks |24|11|1|no|

The first four cases establish optimality with those fixed A sets among arbitrary real opposite colors, not global optimality for n. All eight new mixed-scale cases fail the half-size threshold. In particular the two complete shells have 725 individually qualifying pins but no common union of 31 values covering 64 pins. This is an actual palette obstruction, not a scalar divisibility envelope; the independent union search rejects despite ample individual candidates. The seed masks, scales, shifts, coordinates, decisions, histograms, witness pins, and complete pair recounts are saved in the code and JSON. The root remains open.

## Conditioning the collision budget on a Gaussian ideal

Let A,B be disjoint integer Gaussian masks, sizes a,b>0, all cross norms ≤X. For an ideal J with norm H≤X, write a_i,b_i for the occupancies of the two colors in coset i modulo J. Restrict to mixed cosets with a_i b_i>0. Translate and divide by a generator of J inside each such coset. The normalized masks have cross norms ≤X/H; same-color internal norms ≤4X/H. Let w_i=a_i b_i/(ab), and let q_i(λ,j) be the fraction of local ordered cross pairs congruent mod λ^j in the normalized coordinates. Here λ ranges over Gaussian prime ideals and h=N(λ)^j.

For each coset the two separate normalized same-color internal off-diagonal collision fractions have baselines max(0,1/h-1/a_i), max(0,1/h-1/b_i). The occupancy square identity implies that their average exceeds q_i-(1/a_i+1/b_i)/2. Subtracting the average baseline gives a nonnegative excess at least
max(0,q_i-(max(1/h,1/a_i)+max(1/h,1/b_i))/2).
Summing log N(λ) over all prime-power levels as in the existing clipped budget gives the exact finite upper bound
(1-(1/a_i+1/b_i)/2) log(4X/H) - 1/2 Σ_{λ,j} log N(λ) [max(0,1/h-1/a_i)+max(0,1/h-1/b_i)].
The first factor is the fraction of internal ordered pairs not diagonal, averaged over the two colors. There is no error in this finite statement. Gaussian Mertens as proved in the earlier log-collision note gives the weaker asymptotic upper bound log(4X/H)-1/2(log a_i+log b_i)+O(1) with absolute error, also for a_i or b_i=1. 

Multiplying by w_i and using max(0,sum terms)≤sum max(0,terms) yields a joint collision bound on q_{Jλ^j}, the global fraction of cross differences in Jλ^j:
Σ_{λ,j} log N(λ) max(0,q_{Jλ^j}-T_J(λ,j))
≤ Σ_i w_i [log(4X/H)-1/2(log a_i+log b_i)+O(1)],
where T_J(λ,j)= Σ_i (w_i/2)[max(1/h,1/a_i)+max(1/h,1/b_i)].
Indeed the local normalized congruence λ^j is precisely original difference membership in Jλ^j. The formula is valid even if λ divides J, with multiplicities included. Empty mixed-coset set gives zero on both sides; the normalization is only performed on mixed cosets. This bounds simultaneous nested divisor incidences rather than only the first moments of prime-block hits. It prohibits hiding an unbounded additional single-block divisor gain inside locally dense balanced same-coset clusters: if a_i=b_i=M, H M comparable to X, and each local cross pair has split-prime log mass ≥log d in a dyadic block, applying the earlier single-block bound to the normalized coset gives d=O(1), independent of the number of other cosets. This does not control mixed pairs in different J cosets and is not an unrestricted lower bound or positive construction.

Proof review: the factors of two come from averaging the two normalized within-color distributions, not from the number of conjugate prime ideals. Normalizing the cosets by a Gaussian generator preserves the actual Euclidean geometry up to scale. The Mertens baseline is the same sum as in the preceding equal-size proof, applied separately at the two cardinalities. The inequality max(0,sum) is valid because all w_i are nonnegative. No common full CRT period is required. This is an ordinary argument; the unequal-baseline algebra is staged for Lean, not the analytic theorem. 

## Status

The 426-declaration aggregate failed one noncomputability declaration on run 47507138781; its receipt and logs are preserved and the exact repair has a new checker 47512059468. The current extension is a separate candidate to append only after reconciling that run. The 403-declaration zero-error/zero-warning baseline remains authoritative until the new checker succeeds. No full balanced proof or official root acceptance.
