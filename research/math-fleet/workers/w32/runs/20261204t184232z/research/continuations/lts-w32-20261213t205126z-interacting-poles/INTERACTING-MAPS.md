# Interacting rational pole-pair switches; exact two-map seed and degree budget

RESEARCH ONLY. Exact root Erdos661.erdos_661 is open. Generation 168, acquired by guarded CAS at 23c2446ed33fefe97b58e4dc571ff23e23f34ccd from worker head 06ae9d7409342caa9d78a34d4f41857dd4620b68. Legacy exact target absent. Prior generation 167 expired at 20:42 UTC. STATE.json and CLAIM.json at the run packet root returned 404; PLAN and RESEARCH_OVERVIEW were read. Prior 1084-declaration job successful; this is not a full official root checker. No site signing capability established.

## 1. A general resultant budget

Let s active private denominators Q_j(X)=(X-a_j)(X-b_j) have 2s distinct real anchors. Write S_j=product of the other active Q_k and F_d=sum d_j S_j, with all active Gaussian digits nonzero. Its degree is at most 2s-2. Equality of actual labels is equivalent to polynomial norm equality at a sufficiently large integer evaluation T (integer Cauchy root bound over the finite alphabet); the following budget concerns actual independently realized spectral switches within that exact decoding regime.

Suppose all 2^r independent switch patterns
  F_e=H product_i (U_i+i e_i V_i), e_i in {-1,1},
are realized by active difference words, where H is one fixed nonzero complex polynomial, U_i,V_i real polynomials, G_i=U_i+iV_i of degree d_i>0, with nonconstant phase ratio and no shared real zero at any anchor. A single-factor flip preserves the norm and its ratio at the two anchors of each slot is the same, since F_e(a_j)/S_j(a_j)=F_e(b_j)/S_j(b_j)=d_j. All factors are nonzero at the anchors. Cancelling the other factors gives U_i(a_j)V_i(b_j)=U_i(b_j)V_i(a_j).

Define the symmetric polynomial
  D_i(u,v)=[U_i(u)V_i(v)-U_i(v)V_i(u)]/(u-v).
It has bidegree at most (d_i-1,d_i-1): the numerator is divisible by u-v and polynomial degrees in each variable subtract one. For any two switches i,k with D_i,D_k having no common nonconstant factor in C[u,v], their resultant in v is nonzero (Gauss lemma over C(u)); in the Sylvester determinant its degree in u is at most 2(d_i-1)(d_k-1). The same conclusion holds if a determinant has v-degree zero; by symmetry it is then constant. Both endpoints of every active anchor pair are distinct roots of this resultant. Thus
  s <= (d_i-1)(d_k-1).
This is a restriction on realizable independent switches, not a bound on an arbitrary spectral allocation code. In particular two coprime cubic pair determinants permit at most four active slots. If all pairs of switch determinants have no common factor, at most one d_i-1 is below sqrt(s); the degree budget sum d_i <= 2s-2 then gives
  r <= 1 + (2s-2)/(1+sqrt(s)).
Hence pairwise independent switches of this precise kind give at most 2^{O(sqrt(s))} targets rather than 2^{Theta(s)}. Factors with shared pair-determinant components, correlated allocations, and nongeneric scalar collisions are not excluded. This is an ordinary resultant proof, not a formalized general theorem.

## 2. A saturated two-map seed (not the preceding common-cubic-map construction)

Use four pairs (-1,1),(-2,2),(-10,12),(-16,18), so the intervals overlap heavily and there are two reflection centers. Put
  U1=2X^3-3356X-27864, V1=2X^2+403X+3346,
  U2=2X^3+4152X-42880, V2=2X^2+403X-4162.
Exact arithmetic gives U_i(a)V_i(b)=U_i(b)V_i(a) at all four pairs, gcd(U_i,V_i)=1 over Q[X]. For the two determinant polynomials, the resultant in v is exactly
  3607684096 (u-18)(u-12)(u-2)(u-1)(u+1)(u+2)(u+10)(u+16).
This certifies the pair determinants have no common component involving v. Nor can a common factor in u alone occur: by symmetry such a factor would imply a common v-factor. The degree bound is attained. The two degree-three rational maps U_i/V_i are not Möbius transforms of one another: the four polynomials U1 U2,U1 V2,V1 U2,V1 V2 are linearly independent (exact coefficient matrix rank four). They cannot be functions of a common nonconstant rational map of degree >1, since degrees of composed rational maps multiply, and their degrees are prime three. This is a genuinely interacting pair of maps, unlike a single shared cubic fiber.

Let Q_j=(X-a_j)(X-b_j), S_j=product other Q_k, and e,f in {-1,1}. Direct coefficient expansion gives the identities
  168 (U1+i e V1)(U2+i f V2) = sum_j (A_j+B_j ef+i(C_j e+D_j f)) S_j
with rows (A,B,C,D):
  (-1936032,-22568,232624,-187824)
  (1935360,22568,-232960,187488)
  (33600,407,-4400,3108)
  (-32256,-407,4736,-2772).
Both identities in real and imaginary parts hold as polynomials for arbitrary real e,f. Thus all four distinct Gaussian difference words are actual equal-distance targets at zero for every admissible evaluation; no factorization envelope is substituted. Each slot has four distinct nonzero digits, no opposite pair, and a common squared norm. This can be checked directly from the displayed coefficients. Norm of the target polynomial is 168^2 (U1^2+V1^2)(U2^2+V2^2), independent of e,f.

## 3. Actual primitive balanced Gaussian integer sets

Scale all eight anchors by M divisible by primes up to their largest pairwise integer difference. Replace U,V by M^3 U(X/M), M^3 V(X/M), S_j by M^6 S_j(X/M); the digits are unchanged. Choose T=1 mod M, and T=M a_j mod all prescribed split primes in private block j, beyond the finite primes dividing anchor differences and beyond all local norm widths. CRT permits arbitrarily large T in this class. The 8 integer factors T-M a_j,T-M b_j are pairwise coprime (a common prime divides an anchor difference and is excluded). Thus Q_j(T) are coprime. Define P=product Q_j, w_j=P/Q_j, and V_ef=sum w_j d_ef,j. Point and difference word embedding injective for sufficiently large T by reduction at Q_j. R/P tends to zero as T grows for every fixed finite digit mask. Arbitrarily widely separated blocks and unbounded sum(log p/p) can be imposed by the earlier divergence argument; the unit witnesses below ensure the mass is active rather than padding. Additional non-split factors of Q_j are allowed.

Put t=w_0 on the real axis,
 A={0} union {t-V_ef} union {i w_j: j=1,2,3},
 B={V_ef} union {w_j: j=0,1,2,3}.
The sets have eight points each, disjoint by CRT and no local opposite digit; the origin and t have four actual equal-distance opposite targets. Unit edges from zero to w_j have squared labels w_j^2, of gcd one; for each private prime its own slot witness is nondivisible and another slot witness divisible. These are selected bilateral pins, not an every-pin claim.

A full balanced coupled parity product uses local digits {0,1,d_--,d_-+,d_+-,d_++}. Assign bits 0,1 to 0,1; assign target bits 0,1,0,1 at slots 1,2,3 and invert these four bits at slot 0. Each local bit class has size three. The global parity colors have exactly 648 points each; all four coherent target words have odd bit sum while zero has even bit sum. Unit edges make the spectrum primitive. These sets include all cross-slot and cross-color pairs.

## 4. Exact one-bridge rigidity, independent of height under polynomial decoding

Suppose all but one denominator are centered at the same real reflection center, and the remaining Q0 is not invariant under that reflection. For two actual words with equal polynomial norm and active bridge d0, write their rational functions as C(X)+d0 r(X), E(X)+e0 r(X), r=1/Q0. The cores C,E are reflection invariant. Anchor evaluation gives |d0|=|e0|>0. Subtract the norm identities at X and its reflection X*: cancellation of the equal bridge norm terms gives
  2(r(X)-r(X*)) Re(C(X) conj d0-E(X) conj e0)=0.
The real rational factor is not identically zero, so the real projections along the bridge agree. Since the core reciprocal denominators are linearly independent (evaluate at their separate poles), Re(d_j conj d0)=Re(e_j conj e0) for each core slot. Removing bridge and cross terms from the norm identity yields |C|^2=|E|^2. Thus the imaginary projections satisfy
  Im(C conj d0)^2=Im(E conj e0)^2.
The real rational function field is an integral domain, so there is one global sign relating these imaginary functions, including the identically-zero case. Partial-fraction independence then shows that the complete two-dimensional Gram matrices of the digits agree. Conversely equal Gram matrices always give equal norm. Hence every bridge-active actual label is exactly one Gram class, for arbitrary local alphabets and coupled masks, no assumption of typical edge independence. Bridge-inactive words reduce to a single-reflection univariate private-denominator problem, not an assertion that they are always Gram-rigid. This rules out new beyond-Gram compression at a lone outlying reflection center. It does not handle multiple active bridges.

## 5. Computation and next work

The first independent arithmetic run enumerated complete mixed palettes for 28 square masks (one/two reflection centers and disjoint control), and the two-map seed plus two same-digit controls. It found no extra merger in the 14 two-center square cases; one single-center q=3,b=3 case has one merger. The two-map seed does achieve a genuine extra merger, but the complete n=648 palette is 173155 versus 173156 for each control. Sparse n=8 K=38 vs 39, core n=4 K=5 vs 6; every reflected core pin injective. Exact complete edge and source receipts are recorded separately. The original high-height seed sweep timed out; the successful seed tests use moderate CRT height and direct physical distances, not a claim of generic polynomial decoding. The large-height square sweep explicitly uses the integer root bound. No epsilon/H certificate, no root solution or submission. Same-worker proof review and independently implemented arithmetic only. Future work: correlated allocations sharing pair-determinant components, or smaller evaluation heights with verified actual mergers; independent high-multiplicity switches are now degree-budget limited.
