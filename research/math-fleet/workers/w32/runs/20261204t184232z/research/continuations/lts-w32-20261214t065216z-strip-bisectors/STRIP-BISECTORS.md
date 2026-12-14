# Strip-tag rigidity and pair-dependent primitive bisector capacities

Research-only continuation of the exact open Erdos661.erdos_661 root. This is a restricted-family obstruction and an actual finite construction search, not a root proof.

## Setup

In E=Z[omega] write N(x+y omega)=x²-xy+y². At each selected rational split prime p use its two split coordinates u,v, so N reduces to uv. Choose sets S,T⊂F_p of size q, with 1≤q<p, and permit the exclusive strips (S×T^c) ∪ (S^c×T). An occupied point has a unique tag: vertical with its u∈S, or horizontal with its v∈T. Both colors are arbitrary disjoint subsets of the simultaneous strip mask in a physical origin disk of radius R. No independence assumption on the offsets, points or colors.

## 1. Exact opposite-orientation bisector count

Fix two distinct targets b,c in this local mask. Their equal-distance equation is
 (u-u_b)(v-v_b)=(u-u_c)(v-v_c).
If they have opposite orientations, say u_b∈S,v_b∉T and u_c∉S,v_c∈T, then both coordinate differences are nonzero. The equation defines an affine line with both coordinate projections bijective; it passes through the two distinct corners (u_b,v_c) and (u_c,v_b). In particular the former is in S×T and the latter in S^c×T^c. If h is the number of points of the line in S×T, exactly q line points have u∈S, and exactly q have v∈T. The exact count of eligible line points is
 r_p=2q-2h ≤ 2(q-1).
This is an actual residue intersection count, not a count of attained scalar distances. For q=1 it is zero, and for q=2 it is either zero or two; in the latter case exactly one point has each orientation. In the opposite-orientation case no eligible pin on this line can have equal *zero* local distance to both targets (at least one target has the opposite orientation to the pin, so both component differences are nonzero).

If the targets have different tags but the same orientation, consider the vertical case: u_b≠u_c. When v_b≠v_c, both projections are again bijective and the count is at most 2q. When v_b=v_c, the line is v=v_b∉T, and its eligible points are exactly the q choices u∈S. Horizontal is symmetric. Thus **any tag mismatch forces r_p≤2q**, and opposite orientation improves this to 2(q-1).

## 2. Singleton-strip obstruction (no radius assumption until packing)

Let I be any subcollection of selected primes of width exactly one, and D=product_{p∈I} p. At a fixed physical pin a, two distinct targets b,c with different I-orientation words cannot have the same actual squared distance: equality over E would reduce to the empty opposite-orientation bisector at one p∈I. In each I-word, the sole restricted coordinate at each p is fixed, so its points lie in a single Eisenstein ideal coset of norm D, by CRT. This ideal is principal and has minimum nonzero spacing sqrt(D). Its disk occupancy is at most M=floor((1+2R/sqrt(D))²), by disjoint small disks. Hence the number K of distinct actual mixed distances for nonempty colors of sizes m,n satisfies
 K≥max(m,n)/M.
Indeed use a pin in the smaller color, and at least one distinct label for every occupied word of the larger color. If 2R<sqrt(D) then every word has at most one point, and K≥max(m,n). More generally, R/sqrt(D)=O((log max(m,n))^(1/4)) gives a uniform classical-order lower bound. Thus increasing singleton-strip prime mass and reducing physical radius alone cannot yield the balanced root; the same obstruction holds for prescribed fixed or accuracy-dependent positive imbalances within this radius regime.

## 3. Exact physical primitive line, subset capacity, and mixed-edge energy

For two distinct physical targets b=(b_x,b_y), c=(c_x,c_y), put dx=b_x-c_x, dy=b_y-c_y, a=2dx-dy, e=2dy-dx, k=N(b)-N(c), g=gcd(|a|,|e|)>0. Equidistant pins z=(x,y) obey a x+e y=k. If g does not divide k, there are no integer pins. Otherwise choose one integer solution (x0,y0); all integer solutions are
 z(t)=(x0,y0)+t(e/g,-a/g), t∈Z.
The primitive step w has N(w)=3N(b-c)/g²≥1. Its intersection with the radius-R disk corresponds to a consecutive integer interval of length ell, where ell≤floor(2R/sqrt(N(w)))+1. A selected prime has an exact parameter residue count r_p=|{t mod p : z(t) lies in its strip}|. Since w is primitive, its reduction modulo every p is nonzero. If the targets have different tags modulo p, then p does not divide g: p≠3 and the Gram matrix is invertible mod p, so p|g would imply b=c mod p. Thus the reduction of the primitive line is precisely the local equal-distance line and section 1 applies.

For every subset J of selected primes, the allowed t classes mod D_J=product_{p∈J}p number exactly product_{p∈J} r_p by CRT. A consecutive interval of length ell contains at most ceil(ell/D_J) integers of each class. Therefore the actual physical bisector capacity is bounded by
 C(b,c)=min(ell, min_J ceil(ell/D_J) product_{p∈J} r_p).
A zero count kills the capacity entirely. This uses actual pair-dependent physical lines, not an independence assumption about A,B. One can replace r_p on tag mismatches by the uniform section 1 bounds, or compute it exactly, including at primes dividing g (where the un-divided congruence may be vacuous). The empty subset is ell. For an actual finite experiment the interval may instead be intersected directly with all strips.

Let A have m points and B have n points. For each actual label L and a∈A write m_a(L)=|{b∈B:N(a-b)=L}|. Then
 E_A=sum_{a,L} m_a(L)^2 = mn + 2 sum_{unordered distinct b,c∈B} |A∩bisector(b,c)|.
Cauchy at each a gives n²≤K sum_L m_a(L)². Thus
 K ≥ mn² / [mn + 2 sum_{unordered b,c∈B} min(m,C(b,c))].
Interchanging colors gives a second bound. Both inequalities concern the complete attained mixed palette. A lower bound from this certificate is not a positive construction. The finite replay implements exact primitive line solutions, interval lengths, local r_p, the minimum over all subsets, direct all-strip interval intersection, and actual pin counts.

## 4. Uniform large-prime thin-strip obstruction, including accuracy-dependent imbalance

Suppose a subcollection J of split primes satisfies all of:
 - each p∈J is >2R,
 - each width q_p≤q0,
 - D_J>4R².

For any two distinct targets, some J-tag differs: otherwise their difference is in a common CRT ideal of norm D_J, and its length is ≥sqrt(D_J)>2R. At a differing-tag prime p, section 1 gives r_p≤2q0. Since the physical primitive-step interval has real length ≤2R/sqrt(N(w))≤2R<p, every residue t mod p appears at most once. Therefore every target pair has at most 2q0 actual opposite pins on its bisector. Inserting this bound into section 3 gives
 K ≥ mn/(m+2q0(n-1)).
For m=n this is ≥n/(1+2q0). For 1≤m≤n it is ≥m/(1+2q0), uniformly in the color ratio. If q0≤C sqrt(log n), log n≥1, and m=floor(n/H)≥n/(2H) (n≥2H), then
 K≥ n/[2H(1+2C) sqrt(log n)].
The constant is independent of H. In this restricted large-prime regime the accuracy-dependent imbalance criterion therefore cannot succeed for epsilon below 1/[2(1+2C)]. It is not a statement about arbitrary sparse physical masks or about primes not exceeding the actual diameter. The exact pair-dependent capacity in section 3 remains applicable beyond this regime.

## 5. Actual coupled-offset construction search

The preceding strip experiments chose offsets independently. Here choose a common physical disk and optimize the strip offsets jointly, one swap at a time, against the *physical* weighted occupancy sum of 1+R²-N(z). Take the 2n closest eligible points, split and then swap colors against the exact full mixed-distance histogram. The same seed, prime list, width list, disk and size are used for random-offset and coupled-offset configurations, though the final occupied radii and the random coloring-search sequence differ. All 18 paired comparisons reduced the full attained palette, and all 36 configurations are primitive and have 4R_actual²<P. No binary sign cube is used. The scope minima random→coupled are 99→85, 240→193, 161→131, 312→293, 587→505, and 891→743, at sizes n=12,20,16,24,32,48 respectively. A radial compact Eisenstein control with the same n has 9,14,10,15,20,29 labels, respectively. These controls are not residue-matched or optimized. Thus the new offset coupling compresses the actual scalar palette relative to random strips but does not even approach the compact lattice benchmark. It does not prove a growing weighted-mass little-o saving or an all-large-n result.

The source and complete coordinate sets are experiment.js and experiment.json; replay.js and replay.json verify all 28,224 actual mixed pairs, plus 28,224 compact-control pairs, independently using the (2x-y)²+3y² norm representation and exact integer primitive lines. 27,312 target-pair directions, 81,936 local counts, 41,631 opposite-orientation local cases, 1,161 singleton-mismatch pairs (zero eligible actual pins), and 1,495 actual pinned collisions were checked. The subset-capacity bound strictly reduces the raw line interval cap 10,871 times (10,863 after color-size truncation), and improves the energy denominator in all 72 directions. No theoretical lower bound was contradicted. The full geometric argument remains an ordinary mathematical proof; elementary Lean interfaces are staged separately and are not compiled.
