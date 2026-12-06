# Localized equal-norm fibers under separated split-prime covers

Research-only. Exact target Erdos661.erdos_661 remains open. This is an actual scalar-palette lower bound for a new localized lattice regime, not an envelope estimate.

## 1. Oriented determinant and parity

Let W be a finite subset of Z[i] contained in an arbitrary disk of radius L, possibly centered arbitrarily far from zero. For a squared norm N>0, put W_N={w in W: |w|²=N}. Suppose every norm in the palette is divisible by at least one prime in each of k disjoint blocks of odd split primes. For each N choose one such p per block, and put d_N equal to their product. These primes are chosen for the scalar N, not independently for every representation. For each p fix a root r_p of -1 in F_p. Every vector in W_N has x+r_p y=0 or x-r_p y=0 mod p. Assign a deterministic sign when both vanish. Thus W_N partitions into at most 2^k oriented classes. A subset of the blocks works equally well.

For three distinct z_0,z_1,z_2 in a single class, let u=z_1-z_0, v=z_2-z_0, D=det(u,v). For each selected p both u and v satisfy the same linear congruence, hence p|D by multiplying their equations by the opposite second coordinates and subtracting. Therefore d_N|D. Also x²+y²=N implies x+y=N mod 2, so each of u,v has even coordinate sum and 2|D. Since all p are odd, 2d_N|D. Three distinct points on a nonzero circle cannot be collinear, hence |D|>=2d_N.

The exact identity is
    4 N D² = |u|² |v|² |u-v|².
It is the squared circumradius identity for a triangle, and can be checked without geometry: 2 z_0·u=-|u|², 2 z_0·v=-|v|²; the two-dimensional Lagrange identity gives
    4 |z_0|² D²
      = (2 z_0·u)² |v|² + (2 z_0·v)² |u|²
        - 2(2 z_0·u)(2 z_0·v)(u·v).
Substituting the equal-norm equations gives the stated product. Consequently every same-class triple satisfies
    |u| |v| |u-v| >= 4 d_N sqrt(N).
All three chords have length at most 2L. If d_N sqrt(N)>2L³ then each class contains at most two points, so |W_N|<=2^(k+1). This strengthens an injective projection obstruction: no projection need be injective; the product and the physical localization matter. The factor two in the divisibility statement is sharp even for three blocks, as the exact triangle audit shows.

## 2. Quantitative bound when the determinant threshold is not met

The intersection of a circle of radius r=sqrt(N) with a disk of radius L has total arc length at most 2pi L. If r<=L use the entire circumference as an upper bound. If r>L and the intersection is nonempty, it is a connected minor arc (or a single point): the disk condition on the circle is a single cosine lower bound with positive numerator r²+|t|²-L². The endpoint chord is at most 2L, and the minor arc length is at most (pi/2) times its chord. A tangent or zero-length intersection is handled by one piece.

Partition this arc into at most max(1,ceil(2pi L/(2d_N r)^(1/3))) pieces of arc length at most (2d_N r)^(1/3), breaking ties by half-open intervals. Three points in one oriented class and one piece would have chord product at most 2d_N r, contradicting section 1. Therefore
    |W_N| <= 2^(k+1) max(1,ceil(2pi L/(2d_N sqrt(N))^(1/3))).
The sharper single-piece criterion d_N sqrt(N)>2L³ follows directly from the chord argument, regardless of the arc partition.

This is a fiber bound on actual vectors. If W=A-B has |A|=|B|=n then |W|>=2n-1 by the generic linear ordering argument in the previous packet. If the difference mask is contained in a disk of radius L and every N obeys the strict single-piece criterion, the actual scalar palette K>=ceil((2n-1)/2^(k+1)). There is no assumption on a full CRT period or on residue template density.

For a pinned form, take arbitrary disjoint integer sets A,B of size n>=16, with B contained in a disk of radius L, and all mixed distances covered by the prescribed blocks. Fix any a in A. At most (sqrt(n)/4+1)²<=n/4 integer vectors b-a have norm less than sqrt(n)/8; the box bound suffices. At least 3n/4 pinned vectors have r>=sqrt(n)/8. Let D0 be the product of the minimum primes in the selected k blocks. Their scalar norms each have d_N>=D0. The actual complete palette obeys
    K >= (3n/4)/(2^(k+1) max(1,ceil(2pi L/(D0 sqrt(n)/4)^(1/3)))).
In particular if D0>16 L³/sqrt(n), K>=3n/(4*2^(k+1)).
For fixed k this excludes little-o in that regime. Even for k=o(log log n) the latter lower bound exceeds n/sqrt(log n) by a divergent factor. The bound may be applied with any chosen subset of blocks (or a norm-dependent chosen subset, with the resulting worst-case fiber bound); it does not exclude general sparse masks or blocks with too small products. These inequalities cannot be inverted into a positive construction.

## 3. New physical finite experiment: compact *unscaled* translated masks

Use the same index rectangles A0={(2i+1,2j-1):0<=i<s,0<=j<s+1} and B0={(2i,2j):0<=i<s+1,0<=j<s} as in the preceding diagonal packet, but do NOT anisotropically stretch them or choose CRT lifts. Translate A0 by (2a,2b), then apply the similarity (x,y)->((x+y)/2,(y-x)/2) to both colors. This gives actual integer coordinates, disjoint by parity before the similarity, n=s(s+1), full difference mask a translate of the odd square, actual squared norms ((2a+x)^2+(2b+y)^2)/2 for odd x,y in [-2s+1,2s-1]. All are odd; successive y steps give differences 4 times consecutive integers, so gcd one for s>=2. Symmetries reduce the shift to 0<=b<=a<=1536. Exact tested sizes s=2..8, all four specified separated prime-range scopes. The physical shift is searched directly, not via a full CRT period. A prime range means every prime congruent to 1 mod 4 in that interval.

The generator builds divisibility flags by multiples and an integral-image count of covered odd-square cells. Larger s are nested, so a failed smaller square rejects every larger one. A separate factorization-based direct window scan verifies all counts; for successful shifts the review constructs both actual colors and recomputes every mixed squared distance in BigInt. The three positive shifts, all s=2, in blocks [5,97] and [401,200003], are (a,b)=(424,0),(575,390),(791,0), with K=8,16,8. No positive shift for larger s or other three scopes; exact only in the stated family and finite range. The two axial cases have eight norm values each occurring on two distinct difference vectors. No improvement over compact-grid benchmarks. The triangle threshold holds for all three witnesses. No inference about arbitrary masks, all translations, or arbitrary prime selections.

Files: translation-window-scan.js/json, translation-window-review.js/json. The latter gives actual coordinates, full mixed-pair histograms, and selected primes for every norm. 1,181,953 symmetry-reduced shifts per prime scope (4,727,812 shift-scope decisions), 7,128,998 direct cell checks, 5,126,763 distinct factor extraction steps in the memoized review, 108 complete mixed pairs, 96 oriented slot checks. The three witnesses have no same-class triple, so their determinant audit alone would be vacuous.

## 4. Nonvacuous exact arithmetic audit

circle-triple-audit.js enumerates all integer vectors of nonzero squared norm <=150000, classifies actual norm fibers by chosen split-prime orientations, and checks the determinant identity, divisibility by 2d_N and the product inequality for every same-class triple. Four selected block-index scopes [0], [0,1], [1,2], [0,1,2] for ranges [5,37],[41,197],[401,1009]. 7,800,100 exact BigInt triple checks, 16,512 triples with |det|=2d_N. In the three-block scope, the norm 149285 has selected primes 5,73,409 and triple (-386,-17),(-17,386),(17,-386) of determinant -298570, exactly -2d_N. The first exploratory run rejected a redundant hard-coded prime list (omitted unused gap primes); the completed source computes all split primes by trial division and is authoritative. No independence claim beyond separately implemented same-worker arithmetic and proof recheck. All results are ordinary mathematics and finite arithmetic, not Lean verified.

## 5. Verification and scope

A standalone Lean extension formalizes the algebraic circle identity, slot determinant divisibility, parity facts, threshold algebra, and the concrete 6+6 certificate. It is uncompiled here. The exact 486-declaration pinned research-only checker remains the current pending verification obligation; its source and manifest are left untouched. The 468-declaration clean receipt remains authoritative unless a newer actual receipt confirms acceptance. No local Lean executable, external independent human review, complete root proof, site claim, or official root submission.
