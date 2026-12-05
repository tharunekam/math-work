# Integer Sidon packings from independently dilated Bose charts

Let b be a power of two, n an odd positive integer, q=bⁿ and V=q²−1. Write D for the logarithms of a quadratic Bose affine line in the cyclic group of order V. All translates and reflected translates of a chart are allowed. A chart's W consecutive integer sites may be placed anywhere, even overlapping other chart windows. Marks assigned to distinct pieces are disjoint; their union must have all positive integer differences distinct. The bounds below apply after arbitrary adaptive thinning.

For b=8, n≥3, consider two pieces from each of D and 65D, of at most W=(q+2)² sites each. Their total number of marks is at most

    (2−1/504)q + 40.                                                 (1)

For b=32, n≥3, put u=1025. Choose g=1+kV/3 with k∈{1,2} such that 3∤g. Four pieces from the four multipliers 1,g,u,gu have total size at most

    (2−13/32736)q + 100.                                             (2)

The four chart sets in (2) are pairwise inequivalent under arbitrary translations and reflections. In both cases the chart target scale m=q+2 is not a prime power for these q. The checked Bose construction at 2q supplies at least 2q marks in (2m)² sites. These are obstructions for the indicated generator choices, not for arbitrary independent multipliers or the Erdős 30 doubling statement.

## Physical capacity of a translate intersection

Use two base pools D,E of cardinality q. There are two charts from each pool. Normalize each physical label x by a sign and an arbitrary chart translation so that x has residue d+e_i(d), where d is the base label and e_i(d) belongs to a subgroup H_i of the residue group. Within each chart the residue map from d is injective. Ordinary lifts may repeat the same label.

Set C(t)=|D∩(t+E)|. Let h_D,h_E count the missing labels in each base pool after taking the union of its two retained label sets. Assign each remaining label to one of the charts using it and choose one integer representative. Fix a translate t and a chart from either pool. For each matched pair d∈D, d−t∈E assigned to that pair of charts i,j, the signed difference of the two integer representatives lies in a fixed translate of t+H_i+H_j. Its possible integer values fit in an interval of W_i+W_j−1 sites independent of t. They are distinct: equality would give equal absolute distances from two different within-piece pairs in the global Sidon ruler. This uses disjointness of physical chart pieces, even when their windows overlap.

Write m_ij=|H_i+H_j|, summed below over the four cross-pool chart pairs, and S=∑m_ij. Each residue ordinarily contributes at most two integer representatives. In an integer interval of L sites, the sum over residues of their positive excess above two equals max(0,L−2V). As t varies through all residues, each residue is tried m_ij times for that chart pair. Each omitted base label spoils precisely q incidences with the other full pool. Double counting gives the finite inequality

    ∑_t (C(t)−2S)_+ ≤ q(h_D+h_E) + ∑_{i,j}m_ij (W_i+W_j−1−2V)_+.   (3)

To convert this to marks, all occurrences beyond the first for each label within its own piece produce distinct positive distances divisible by V. Across all pieces there are at most floor((W−1)/V) such extras for W=max W_i. For the two pieces of the same pool, every common label yields a distinct signed integer difference with residue in a fixed coset of their subgroup sum. Hence their shared labels number at most |H_i+H_j|(1+floor((2W−2)/V)). If T is the sum of these two within-pool subgroup sizes, the total mark count is at most

    2q−h_D−h_E + floor((W−1)/V) + T(1+floor((2W−2)/V)).             (4)

For the pure D,E construction, H_i is trivial for all pieces, S=4,T=2. For the perturbed construction take H_i trivial in charts D,E and the order-three subgroup in gD,gE. Indeed (g−1)d is always in that subgroup. Then S=10,T=6.

## The rich translates of a Gold power

Let σ(x)=x^(b²), u=b²+1, F=𝔽_q and L=𝔽_(q²). Since n is odd, u is coprime to V: modulo u, b^(2n)−1≡−2, and u is odd. Choose θ∈𝔽_(b²) with θ+θᵇ=1. Then θ∉F, θ^q=θ+1 and θ^σ=θ. We may use θ+F for the Bose line, since every affine F-line avoiding the origin is a scalar multiple of it. For clarity, the stabilizer of a line a+F with a∉F under scalar multiplication is trivial: a scalar stabilizing it must first stabilize its direction F, and (s−1)a∈F then forces s=1. The number of affine lines avoiding zero is (q+1)(q−1)=V. Thus C(t) for E=uD ranges over the intersection sizes of the curve (θ+F)^u with all affine F-lines avoiding zero.

In coordinates in the basis 1,θ, the curve at x∈F is

    (A+x^(σ+1), B+x^σ+x),

where A,B depend only on θ. For a line X+hY=c, substitution and translation x=y+h leave an equation y^(σ+1)+(h^σ+h)y=k with k varying freely with c. The fixed field of σ on F is 𝔽_b because n is odd. If h^σ+h≠0, choose v with v^σ=h^σ+h and divide after y=vz. The resulting fibers are those of f(z)=z^(σ+1)+z. Exactly q−b slopes are of this kind. For each of the remaining b slopes, the monomial y^(σ+1) is bijective. The remaining direction Y=c has q/b nonempty fibers of size b.

For f, count ordered triples (x,x+d,x+td) in the same fiber, with d≠0 and t∉{0,1}. With w=x/d, the two equations are equivalent to

    w^σ+w=1+d^(−σ),       (1+t^(σ−1))w=1+t^σ.

For t∈𝔽_b other than 0,1, the second equality is impossible. For each t∉𝔽_b it determines exactly one w. The value 1+w^σ+w has relative trace 1 into 𝔽_b, since n is odd. It is nonzero and determines a unique nonzero d. This proves the total triple count q−b.

Each nonzero fiber f(x)=k that contains three points contains exactly b+1. Its points are the fixed points of the invertible semilinear map x↦k/(x^σ+1) of the projective line over F; infinity is not fixed. After conjugating three fixed points to 0,1,∞, the map still has companion automorphism σ, and its projective linear part fixes these three points, hence is the identity. Its fixed line consists of the b+1 points over 𝔽_b. The fiber k=0 has just 0 and 1. Dividing the total ordered triple count by (b+1)b(b−1) gives exactly (q−b)/[b(b²−1)] rich fibers per ordinary slope.

A line through zero meets this curve in at most one point. The original affine line used distinct nonzero F-directions, and u acts bijectively on their cyclic quotient. Hence removing lines through the origin removes none of the rich fibers. We obtain precisely

    # {t:C(t)=b+1} = (q−b)²/[b(b²−1)]      (b≥4),
    # {t:C(t)=b}   = q/b                    (b≥4).

All other translates have at most two marks. For q=512,b=8 direct enumeration of all 262143 translates gives the histogram 0:115359, 1:35336, 2:110880, 8:64, 9:504.

## Quantitative conclusions

Here W=(q+2)², so 2W−1−2V=8q+9. Also floor((W−1)/V)=1 and 1+floor((2W−2)/V)=3 in the stated parameter ranges. For b=8, (3) has threshold 8 and gains (q−8)²/504 from the rich translates. Equations (3) and (4) give mark count at most

    2q+7 + 4(8q+9)/q − (q−8)²/(504q),

which implies (1) for q≥512. For b=32 the threshold in (3) is 20. Each of the (q−32)²/32736 translates of size 33 contributes 13. Dropping the additional nonnegative contribution of the size-32 translates gives mark count at most

    2q+19 + 10(8q+9)/q − 13(q−32)²/(32736q),

which implies (2) for q≥32768.

For the independence assertion in (2), the quadratic Bose line D is cyclic Sidon: equality of two logarithmic sums gives (θ+x)(θ+y)=(θ+z)(θ+w), so comparison of the coefficients of 1,θ yields equal sums and equal products of the two pairs in F. Thus the pairs agree unordered. The same holds for E=uD. It implies |A∩(t−A)|≤2 and |A∩(t+A)|≤1 for t≠0, for either pool A. The sum bound also holds for t=0.

If one of D,gD were a translated or reflected translate of one of E,gE, invertibility of g would put E inside at most three translates of D or of −D: the perturbations of g and g⁻¹ both belong to the order-three subgroup. In the first case q≤3(b+1) by the exact maximum of C, which is impossible. In the second case every |D∩(t+E)|≤6 by the cyclic Sidon sum bound, although rich translates of size 33 exist.

Within either pool A, suppose gA=t−A. Every gd lies in d+H for |H|=3, so q≤6 by the same sum bound. If gA=t+A, each residue h∈H different from t admits at most one original d with gd=d+h∈t+A by the cyclic Sidon difference bound. If t∉H this would give q≤3. Otherwise at least q−2 labels lie in the one coset where (g−1)d=t. Its kernel has index 3. Any k labels in this coset give k(k−1) distinct nonzero elements in the kernel, so k(k−1)≤V/3−1. This rules out k≥q−2 for q≥32. This proves actual chart inequivalence, independently of any classification of Bose multipliers.

The simpler label-overlap principle also excludes some independent generators without any finite-field character estimate. For multipliers v_i,v_j on one base pool, common labels yield distinct signed physical differences in at most V/gcd(V,v_i−v_j) residues. With two copies each of 1 and g and the same W, the total mark count is ≤q+7+12·3=q+43 for q≥32. The full-index pair (1,65) in (1) escapes this elementary test; its obstruction uses the translate intersections in (3).


## Computational checks

Run `python crosscheck.py` and `python verify_rich.py` from this directory. The corresponding saved outputs are `correlations.json` and `rich-checks.json`. The first builds a quadratic binary extension and independently enumerates all translated intersections for q≤512, including b=8, q=512. The second checks all normalized polynomial fibers in five fields up to q=32768, including b=32, and the physical inequalities on 450 seeded toy packings with positive surplus. It independently verifies the 14-mark, m=6 example's four chart memberships and its 91 distinct positive differences. None of the finite checks is needed for the proof of (1) or (2).
