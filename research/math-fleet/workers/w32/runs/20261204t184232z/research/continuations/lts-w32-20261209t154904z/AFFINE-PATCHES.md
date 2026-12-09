# Affine Bezout patches and distributed triple fibers

Research only. Root remains open.

## 1. Actual affine patch construction

Continue generation 96's exact row-column type model (two 2x2 blocks of split primes, common orientation, disjoint parity). For a bilaterally erased type pair, write A ⊂ Pg Z[i], B ⊂ Lg Z[i], with g a common Gaussian factor of norm S, P,L coprime odd products of exclusive primes, m=PL, M=2m. Choose integer u,v with Pu-Lv=1 and u even, v odd (shift the Bezout solution by L,P if necessary). For an odd offset h coprime to PL, use patches

    a/g = h P u + M (x+iy),  b/g = h L v + M (x'+iy').

These have opposite parity. The exact mixed difference within one phase is h + M ((x-x')+i(y-y')). Filter all candidates for the exact local type, cap and parity, rather than assuming that the entire patch is valid. Choose orbit representatives by norm, then close under the four quarter-turns. Other phases give at most four relative coset offsets, not a single difference formula. Actual labels for each patch pair are the norms of a difference set (not an envelope of admissible divisors); if the index sets have diameter O(sqrt(n)), this gives O(n) labels per phase, not little-o. Small affine patches can reduce complete finite palettes by global repetitions even when every pin has at most two points at any one distance.

The saved source affine-grid.js uses generation 96 raw input, with two skewed block pairs, four sizes, first and subperiod caps. Of 16 cases, eight improve and eight are unchanged because no patch fits in the medium-skew scopes. 96 feasible evaluated trials, 11 accepted type-pair replacements. In each of eight improvements the maximum radius is EXACTLY unchanged from the already erased baseline. For the larger-skew first cap at n=256, K=14708 vs 15271; at subperiod cap K=13884 vs 14830, with changed type-pair palettes 142 vs 733, and 159 vs 582. All complete palettes primitive, all mixed pairs covered by a shared split prime in each block, exact subperiod radius. All pinned fibers have size ≤2. These are actual cross-distance counts, not grid-order improvements or asymptotic certificates.

## 2. Primitive scalar-coset determinant bound

In normalized Gaussian coordinates let a pin be fixed, and let a target patch lie in b0+M Z². For three equal-distance targets, write their vectors from the pin as z,z+M w,z+M t. For each difference,

    2 z·w = -M N(w),    2 z·t = -M N(t).

Put m0=M/gcd(M,2). It follows that m0 divides z·w,z·t. If gcd(z1,z2,m0)=1, then m0 divides det(w,t): indeed z1 det(w,t)=(z·w)t2-(z·t)w2 and z2 det(w,t)=(z·t)w1-(z·w)t1, and apply Bezout. (Without the primitivity hypothesis one can replace m0 by m0/gcd(z1,z2,m0).) Three distinct points on a positive-radius circle are noncollinear, so the physical doubled triangle area is a nonzero multiple of M² m0. If the patch diameter is D, det of two sides has absolute value ≤D². Thus D²<M² m0 forces every fiber to have ≤2 points, for every pin satisfying the primitive offset condition.

For a fiber of k≥3 points, their convex polygon has k vertices because they lie on one circle. Fan triangulation into k-2 disjoint-interior triangles, each of area at least M² m0/2, gives (k-2) M² m0/2 ≤ area ≤ D², the last inequality by the axis-aligned bounding rectangle. Hence k≤2+2D²/(M² m0). This is an actual fiber bound; it does not require the pin to lie in the target disk. Union over h patches gives h times this bound.

## 3. Parity sharpening, sharp on constructed triples

In the bilateral model M=2m, m=PL odd, z has odd coordinate sum by disjoint parity. The equality z·w=-m N(w) modulo 2 yields (z1-1)w1+(z2-1)w2=0 mod 2, since squares equal their base modulo 2. Exactly one coordinate of every w is therefore even, the same coordinate for all differences. The determinant is even, and also divisible by odd m, so it is divisible by M. The same proof with t applies. Thus each doubled triangle area is a nonzero multiple of M³, and

    fiber size <= 2 + 2 D²/M³.

In the four-type model, for p|P the A pin is 0 mod p after normalization and the B point is not divisible by the rational prime p; for p|L reverse the roles. The shared factor g is coprime to P,L. Thus gcd(z1,z2,m)=1 at every such mixed edge. The condition is automatic from exact exclusive statuses, not a generic property of arbitrary point sets.

Let physical R bound both clouds; normalized target diameter D≤2R/sqrt(S). With 4R²<Q=SPLU (unused product U), for B lying in h scalar patches as above and any opposing pin,

    K >= |B| / [ h (2+8R²/(S M³)) ]
      > |B| / [ h (2+ U/(4 P² L²)) ].

For |B|≥c n with c>0 and h bounded, little-o(n/sqrt(log n)) requires U/(P² L² sqrt(log n))→infinity. This is a stronger necessary condition than the generation-96 radial bound U/max(P,L) for these bounded-patch masks only. If h grows the denominator must retain h; no unrestricted lower bound is claimed. Also, if 3R²/S<M³ then no triple is possible: det(b-a,c-a)=det(b,c)+det(c,a)+det(a,b), each of the three absolute determinants ≤R²/S in normalized coordinates. In the old skewed type-0 pair U=65537*1000000009, U/(P²L²)≈8.84<32/3, so even the full subperiod cap forbids triples in a single affine patch. This explains why simply enlarging the old patch search cannot produce moderate fibers.

## 4. Constructive parity-sharp translated triples

Increase the unused slot in the first block from 65537 to the split prime 786433=228²+857²; keep 1000000009 in the other block. Trial division certifies all eight primes in the experiment. In the type-0 pair P=1417, L=1921, S=505, g=(1+2i)(1+10i), M=2PL=5444114. Choose x=(i,1), y=(i*j-M,j) so det(x,y)=M. Set

    v = ((-N(x)*y2+N(y)*x2)/2, (N(x)*y1-N(y)*x1)/2).

The construction keeps only integer v with odd coordinate sum and gcd(N(v),PL)=1. Cramer's rule (or direct dot products) gives 2v·x=-M N(x), 2v·y=-M N(y). Hence v,v+Mx,v+My have exactly the same squared norm, and their doubled triangle area is exactly M³, proving the divisibility scale is attained. The gcd condition excludes isotropic residues at the exclusive primes, stronger than scalar primitivity. Choose a pin a in P Z² satisfying a+v∈L Z² by CRT (or reverse colors), with the proper parity. Translations by M Z² preserve these requirements and the entire three-distance equality. Multiply by g. Filter shared and unused prime statuses and cap exactly. Pack disjoint quarter-turn orbits of pins and their translated target triples; fill remaining quota with valid nearest erased points. No single large shell is imposed.

Search finds 539 eligible algebraic patterns, uses the 30 smallest, tests 180 complete configurations at n=64,128,256 across one-sided and bilateral distributed modes, compares actual complete palettes and retains primitive minima among the tested configurations. The n=256 bilateral configuration has 16 distinct pins of EACH color with an attained fiber of size 3; no pin has fiber above 3. Its full K=14627 vs fully erased control 14830, local paired type-0 K=490 vs 733. The maximum squared physical radius is unchanged: 214757422158938782035098. Every saved configuration has exact two-block coverage, primitive spectrum, disjoint balanced parity and radius below subperiod cap. At n=64,128 the bilateral palette is slightly worse (945 vs 944, 3720 vs 3714), and all one-direction variants are worse. Distributed triple fibers alone do not imply global gain. This is a finite positive construction of moderate fibers, with genuine complete-palette improvement at n=256, not an unbounded family. The prime choices, coefficient range, greedy packing, radius cap and objective were selected by the worker; no global optimum or growing weighted prime mass is claimed. The same four-type completion issue persists if only unused primes grow.

## 5. Review and verification

Separate exact replay from committed JSON using expanded dot products and independent split-coordinate tests. Affine grid replay: 32 configurations, 696320 complete mixed pairs, 61440 type checks, 32512 primitive offset tests, 30544 per-phase fiber bounds, 231072 synthetic general coset triple determinant checks and 8071 polygon bounds. Distributed replay: 9 configurations, 258048 complete mixed pairs, 21504 point type checks, 516096 shared prime tests, 8 prime checks (32539 trial divisors), 88 rotated designated pins with 264 actual witness edges, 88 sharp doubled-area checks, and 65120 odd-parity synthetic triple checks, 2396 polygon bounds. The two replays total 954368 complete mixed pairs, counting controls repeated across caps and experiments. No floating-point distance arithmetic; prime generator search uses sqrt only to propose integers, with exact norm check. Witness membership and equal labels are independently checked. This is separate same-worker review, not external human or kernel verification.

Elementary algebra is staged in AffinePatch.lean, uncompiled. Aggregate candidate unchanged: prior 496-declaration clean research receipt remains authoritative, 501-declaration run 48256261168 queued. Root open, no official checker acceptance or upstream filing. Next: exploit several moderate fibers per pin instead of one triple, with variable patch moduli and many-prime mass while respecting the parity-sharp area cost; preserve epsilon/H fixed-proportion criterion.
