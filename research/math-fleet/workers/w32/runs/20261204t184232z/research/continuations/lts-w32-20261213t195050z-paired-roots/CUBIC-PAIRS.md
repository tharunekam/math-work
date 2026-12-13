# Interleaved cubic-pair construction: many actual spectral factors and a bilateral sparse gadget

RESEARCH ONLY; separate construction scope. The preceding paired-pole obstruction depends on disjoint anchor intervals. The following actual Gaussian integer construction exploits highly overlapping intervals and produces exponentially many spectral factors, not just a modular envelope. Its complete palettes remain far from root-scale compression.

## 1. Cubic fibers with rational two-point anchors

Let h_0(X)=X^3-3X. The conic u^2+uv+v^2=3 has rational points
    u=1-3(1+t)/(1+t+t^2), v=1-3t(1+t)/(1+t+t^2), t integer >=2.
Then h_0(u)=h_0(v)=h_0(-u-v). For t>=2, u increases toward 1, v decreases toward -2, and the third root a=-u-v=1+3t/(1+t+t^2)>1 decreases. The ranges of u and v are disjoint. The third roots and their h_0-values are distinct and nonzero (h_0(a)=0 for a=sqrt(3), irrational).

Fix r>=1, b=2r+2. Choose b such pairs, with third roots a_j, so the 2r-by-b evaluation matrix of functions
    h_0(a)^k, a h_0(a)^k, 0<=k<r
is full spark (every 2r columns independent). Existence: these functions have distinct degrees 3k and 3k+1, so are linearly independent. Inductively maintain independence of every subset of at most 2r columns; for each prior independent subset of fewer than 2r, a nonzero linear functional annihilating its span gives a nonzero polynomial on the new evaluation column, hence rules out only finitely many possible third roots. Avoid the union of finitely many excluded roots. The rational conic parameter set is infinite.

Scale all anchors by a positive integer D clearing denominators and divisible by all primes <=2b. Set h(X)=X^3-3D^2 X; denote scaled anchors u_j,v_j, scaled third root a_j, and z_j=h(a_j)=h(u_j)=h(v_j). Scaling multiplies rows by nonzero constants and preserves rank. Set Q_j(X)=(X-u_j)(X-v_j), P(X)=product Q_j(X), S_j=P/Q_j. All 2b anchors are distinct. Since h(X)-z_j=(X-a_j) Q_j(X), we have 1/Q_j(X)=(X-a_j)/(h(X)-z_j).

The rational nullspace has dimension two and no coordinate identically zero (each column is in the span of other 2r columns). Pick independent rational vectors and clear their denominators to obtain Gaussian integer coefficients c_j with no zero coordinate, satisfying
    sum c_j z_j^k=0, sum c_j a_j z_j^k=0, 0<=k<r.
Define H(X)=sum c_j S_j(X). It is nonzero by anchor evaluation. Expanding 1/(h(X)-z_j) at infinity, the first r terms vanish after summing the numerator X-a_j times c_j. More explicitly the finite geometric expansion with exact remainder gives H(X)/P(X)=O(X^(-3r-2)), so deg H<=2b-2-3r. This is a degree bound, not an asymptotic approximation used in a distance identity.

## 2. Genuine 2^r spectral factors

Choose distinct positive integer constants C_l. For signs sigma in {-1,1}^r put
    G_sigma(Y)=product_l (Y+i sigma_l C_l), d_{sigma,j}=c_j G_sigma(z_j).
The polynomial G_sigma(h(X)) H(X) has degree <=2b-2 and agrees at both anchors of each slot with d_{sigma,j} S_j evaluated there. Thus by interpolation at 2b distinct real anchors,
    sum_j d_{sigma,j} S_j(X) = G_sigma(h(X)) H(X)
identically. All 2^r distinct sign words have identical polynomial norms: N(G_sigma(h(X)))=product_l (h(X)^2+C_l^2). They give 2^r distinct actual target points at the same distance from the origin at any real evaluation with H(T) nonzero, since for sufficiently large T the finitely many nonzero polynomial differences cannot vanish. This is not just an envelope of factorizations: every word is realized.

Choose C_l=M*3^(2^l) for l=0,...,r-1 and positive integer M outside a finite set. For any fixed nonzero z_j and distinct signs, the difference G_sigma(z_j)-G_tau(z_j) as polynomial in M has nonzero linear coefficient i z_j^(r-1) sum_l (sigma_l-tau_l)3^(2^l), so is not identically zero. The sum G_sigma(z_j)+G_tau(z_j) is nonzero at M=0. Hence for each j all local targets are nonzero, distinct, and no pair is opposite, by avoiding finitely many M. Small filler coincidences can also be avoided by scaling c_j simultaneously. The local target norm alone need not distinguish signs. At r=1 if two c_j have different complex phases and distinct z_j, then the mixed dot products differ under flipping G: Re(c_j conj(c_k) [(z_j+iC)(z_k-iC)-(z_j-iC)(z_k+iC)])=-2C(z_k-z_j) Im(c_j conj(c_k)). Nonzero in the executed seed. These are genuine beyond-Gram collisions.

## 3. Private CRT, primitive balanced masks and bilateral selected fibers

Choose T by CRT exactly as in PAIRED-POLES.md, but using these overlapping real anchor pairs. All anchors are multiples of the small-prime primorial; for a prime dividing any anchor difference the forbidden residues do not exhaust the field. Prescribe arbitrary disjoint separated split-prime blocks outside this finite bad set and beyond local norm bounds, and T equal to one anchor modulo every prime assigned to that slot. Then all linear integer factors are pairwise coprime. Increase T to make all Q_j positive and above the coordinate-difference widths, all necessary scalar-decoding bounds, and the raw physical radius relative to P as small as desired. Each prescribed prime has actual divisibility/nondivisibility witnesses below; unbounded weighted prime mass follows from the same split-prime divergence used by earlier blocks. Extra prime factors may be nonsplit.

Write w_j=P(T)/Q_j(T), V_sigma=sum_j w_j d_{sigma,j}=H(T)G_sigma(h(T)), t=w_0 (on the real axis). Let m=2^r and define
    A={0} union {t-V_sigma : all sigma} union {i w_j : 1<=j<b},
    B={V_sigma : all sigma} union {w_j : 0<=j<b}.
The embedding of the enlarged digit alphabet is injective by reduction of each coordinate modulo Q_j. The sets are disjoint: a full target has all slots nonzero, a reflected target has all slots j>0 nonzero, and a reflected target cannot equal an unreflected target because no local target is opposite another. The single-slot fillers and origin are distinct from these and from each other (b>=4). Thus |A|=|B|=m+b. The origin in A has m actual equal-distance opposite targets, and t in B has m actual equal-distance opposite targets t-V_sigma. For each private prime p in block j, the edge from zero to w_j has squared distance w_j^2 not divisible by p, and zero to w_k (k!=j) is divisible. These unit edges give complete spectrum gcd one. No inactive padding primes. Both masks lie in a raw disk of radius <=(max local L1 coordinate plus one)*sum w_j, so R/P->0 with growing T.

This is a sparse genuine bilateral selected-pin construction with n=2^r+2r+2 and selected multiplicity 2^r, not every-pin multiplicity and NOT a full palette bound. In fact the shared H factor reduces the core, after similarity, to a Gaussian product sign cube. The added unit/filler points prevent common spectrum scaling but do not make the core compress the complete palette.

A dense full product is also possible: in each slot take the m targets and 0 plus m+1 small fillers, color locally into equal size m+1 groups, with 0 in the even group and the m targets in the odd group except at the first slot where they are all even. Assign 1 to odd in every slot. Since b is even, each full target word has odd color parity; all unit edges remain. Parity product gives balanced n=(2(m+1))^b/2. This is only a selected-pin certificate, not an asymptotic palette upper bound.

## 4. Exact complete reflected-core palette

For the unaugmented disjoint sets A0={-V_sigma}, B0={V_tau}, both of size 2^r, consider D0={l:sigma_l!=tau_l}. The polynomial G_sigma(Y)+G_tau(Y) factors as a common signed product over l notin D0 times
    2 Re(product_{l in D0}(Y+i sigma_l C_l)).
After taking norm, the common factors are exactly product_{l notin D0}(Y^2+C_l^2) times the real-square factor. For j in D0, the real polynomial in the latter factor does not vanish at Y=i C_j: one of the two conjugate products is zero, the other nonzero because all C_l distinct positive. Therefore the polynomial norm label determines D0, even without superincreasing C. For fixed D0, the real monic factor determines the relative signs when |D0|>=2: the coefficient of Y^(|D0|-2) is minus sum_{i<j in D0} sigma_i sigma_j C_i C_j. With C_i=M*3^(2^i), the products divided by M^2 are distinct powers of 3 (unique binary pair exponents); signed base-3 sums determine all relative signs (largest differing power exceeds sum of all smaller differences). Up to global simultaneous reversal these are exactly 2^(|D0|-1) patterns for nonempty D0; empty D0 gives one. The case |D0|=1 gives a single pattern. Hence the exact norm-polynomial palette has (3^r+1)/2 labels. By taking T so large that Y=h(T) exceeds the integer Cauchy bounds for all nonzero norm-polynomial differences, this is also the actual complete scalar palette, after multiplying by the common nonzero N(H(T)). The sets are disjoint since G_sigma+G_tau is monic up to leading coefficient two and is nonzero at sufficiently large T. For any fixed sigma, D0 determines tau, so every opposite pin in this reflected core is injective in distance. The core cannot give root-scale compression, even for arbitrary submasks, in the exact decoding regime. This is a different algebraic sign mechanism from the independent multiquadratic cube; the support obstruction persists.

## 5. Exact finite tests and limitations

Five sparse gadgets (r=1..5, b=4..12), complete mixed palettes for both colors and the full reflected cores, plus r=1 full parity-product masks at n=648 with interleaved cubic poles and matched local-alphabet disjoint-pole control. All direct squared distances are exact arbitrary integers. Results: n=6,10,16,26,44 gives K=29,77,192,489,1322, selected multiplicities 2,4,8,16,32 in both colors; core K=2,5,14,41,122. Full n=648 cubic K=186141 vs control 186142 (both primitive). Only one actual extra label merger in that full comparison; far worse than compact grid. The finite selected split primes are separated by roughly doubling and support unit-edge divisibility witnesses; their finite weighted mass does not assert asymptotic improvement. Height can be enormous. The full-product and sparse-gadget construction are not identical-radius comparisons. The ordinary interpolation and spectral proofs are not fully Lean formalized. Same-worker separate exact implementations/review, no external reviewer. No root proof or upstream filing.
