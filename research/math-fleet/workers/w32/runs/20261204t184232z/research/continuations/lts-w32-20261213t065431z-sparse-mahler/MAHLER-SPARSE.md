# Degree-free phase-retrieval obstruction for sparse coupled integer polynomials

RESEARCH_ONLY. Exact target Erdos661.erdos_661 remains open. Separate scope from generation 159's angular budget, with no shared STATE, CLAIM, aggregate or registry mutation. Starting branch head 8c54a2a202d16f2a719baa5dbdef2f0198f5e83d.

## A. Mahler allocation bound, independent of support span

Let H be a nonzero real integer polynomial, write H=z^t F with F(0) nonzero, and set e=sum_j H_j^2. Use Laurent inversion H*=H(1/z). The autocorrelation HH* determines e and the support span m=deg F (highest nonzero Laurent lag; the coefficient is F_0 F_m !=0).

For every fixed autocorrelation R, the number of possible normalized shapes F up to overall sign is at most e^beta, where

    theta = 1.324717957... is the real root of x^3-x-1,
    beta = log(2)/(2 log(theta)) = 1.2324... .

Proof. The polynomial z^m R=F(z) z^m F(1/z) is fixed. Take primitive integer irreducible representatives of factors over Q, identifying associates up to sign. Reciprocal sends each factor to another primitive irreducible factor. Self-reciprocal multiplicities are fixed. For a nonself pair of irreducibles with total multiplicity t in F, the product fixes t and permits at most t+1 <= 2^t allocations. Scalar integer content magnitude is fixed by Gauss's lemma. Let r be the sum of t across all nonself orbits. Every nonself primitive irreducible has Mahler measure at least theta by Smyth's nonreciprocal theorem (monic up to sign), or at least 2 if its leading coefficient has magnitude >=2. All other primitive factors have measure >=1. By multiplicativity theta^r <= M(F). Jensen's inequality for log, followed by Parseval, yields M(F) <= (sum F_j^2)^(1/2)=sqrt(e). More explicitly use concavity of log on |F|^2+delta and let delta decrease to zero; finitely many unit-circle roots have integrable logarithmic singularities. Therefore the allocation count is <=2^r<=e^beta. No degree, gap, bounded width, factor independence or non-overlap hypothesis is needed.

Reference for the nonreciprocal theorem: C. J. Smyth, "On the product of the conjugates outside the unit circle of an algebraic integer", Bull. London Math. Soc. 3 (1971), 169–175. See also Smyth's survey https://www.pure.ed.ac.uk/ws/portalfiles/portal/1874954/Smyth240707.pdf (equation (15)); the theorem is applied only to irreducible factors, not a possibly anti-reciprocal product. This is a classical input, not a historical-novelty claim.

## B. A maximal-energy pin removes the translation factor

Let A,B be arbitrary disjoint balanced finite sets of integer coefficient polynomials of degree <=D, evaluated at a unit complex z that is injective on endpoints and decodes all attained mixed autocorrelations exactly. Translate both masks by any common integer polynomial if useful. Write E=max_{P in A union B} ||P||_2^2, choose a pin a attaining E (interchange colors if necessary), C=||a||_1. Nonempty disjoint masks imply E>=1 and C>=1.

For H=a-b, b in the opposite color, e=||H||_2^2>0 and ||a-H||_2^2<=||a||_2^2 imply 2<a,H> >= e. For a fixed normalized shape F up to sign, write H= +/- z^t F. Put c_t=sum_j a_j F_{j-t}, extending coefficients by zero. Each allowed shift requires |c_t|>=e/2 and determines at most one sign. The full integer shift sum satisfies

    sum_t |c_t| <= ||a||_1 ||F||_1 <= C e,

because each integer coefficient satisfies |f|<=f^2. Hence at most 2C signed shifts of each shape are feasible at the maximal pin. This proof does not replace actual distance labels by an upper-envelope count: the exact decoder identifies each attained label with one actual autocorrelation. All targets in its pinned fiber have the same e.

Consequently for each attained label L from this pin,

    m_L <= 2 C e(L)^beta,

and summing gives n <= 2 C sum_L e(L)^beta. Since ||a-b||_2^2 <= 4E, the complete mixed palette satisfies

    K >= n / (2 C (4E)^beta).

For arbitrary balanced constant-weight binary masks with weight s, C=E=s and e<=2s, so

    K >= n / [2s (2s)^beta].

This is a degree-free root-scale obstruction when s=O((log n)^(1/[2(1+beta)])), about log(n)^0.224, even for arbitrary sparse coupled masks and arbitrarily wide bands. This is not a general Euclidean lower bound; it relies on integer coefficients and exact autocorrelation decoding. For arbitrary masks the weighted inequality may be sharper than the maximum-energy corollary. A common shift of coefficients or common polynomial translation of both colors is harmless.

## C. All disjoint shift layouts of the previous full homometric alphabet

In the previous HOMOMETRIC-BLOCKS.md family with h=2^d, Q=h^2+h+1, k free slots and one parity anchor, every nonzero local difference has nonzero constant coefficient; the previous exact local alphabet argument proves this. Choose the first free-slot difference nonzero, all other k-1 free-slot differences arbitrary. For each word choose representatives and deterministic opposite-parity anchor toggles. Disjoint coefficient bands give >=(Q-1)Q^(k-1) distinct directed difference polynomials with nonzero constant coefficient (thus no translation ambiguity at all). Every such polynomial has energy <=(k+1)(d+1)C0^2, C0=product_j(1+b_j), since nonnegative slot coefficients have magnitudes <=C0. Apply A, now including both signs. The ACTUAL complete palette, under exact decoder, obeys

    K >= (Q-1)Q^(k-1) / [2 ((k+1)(d+1) C0^2)^beta].

At fixed d and fixed b_j, n=(h+1)^k, so K/n grows exponentially divided by a polynomial in k. This extends the former compact-degree bound to every disjoint shift layout, regardless of gap size, lag overlap or Sidon property. It does not cover sparse coupled submasks with small difference sets, changing alphabets with unbounded coefficient energies, or exceptional scalar mergers.

## D. Rational angle exact decoder and a sharp outer-lag obstruction

Let gamma=a+ib with nonzero coprime integers a,b of opposite parity, P=N(gamma)>1, and z=gamma/conj(gamma). The primitive irreducible quadratic over Q is

    P z^2 - 2(a^2-b^2) z + P = 0.

Primitivity: any common odd prime divisor of P and 2(a^2-b^2) divides both a and b, impossible; P odd. Nonreal roots ensure irreducibility. By Gauss's lemma, any nonzero integer polynomial vanishing at z has leading coefficient divisible by P. Consequently binary masks evaluate injectively for any such gamma, and for constant-weight s binary masks no two distinct actual autocorrelations can merge if P>4s (each coefficient of a cross autocorrelation has magnitude <=2s). This also holds for arbitrary coprime Gaussian choices over selected split-prime powers. Unlike a finite-avoidance statement, it is explicit.

More precise: let H_1,H_2 have coefficients in {0, +/-1}, nonzero endpoints after stripping shifts, common span m, and equal scalar squared norm at z. At lag m-j each autocorrelation has absolute coefficient <=j+1, because there are only j+1 possible pairs of positions at that lag. If j is the first lag discrepancy scanning from lag m down to 0, the leading coefficient of the nonzero shifted Laurent difference is nonzero, divisible by P and has magnitude <=2(j+1). Thus j >= ceil(P/2)-1. In fact equal scalar labels force common span: for any split p^f exactly dividing P with the corresponding Gaussian prime pi dividing gamma, the numerator H_hom=sum H_j gamma^j conj(gamma)^(D-j) has v_pi=f min supp H, and v_conj(pi)=f (D-max supp H), since the extremal terms have coefficient +/-1 and strictly least valuation. Thus v_p(N(H_hom))=f(D-span H). This is an actual pair-dependent divisor, not a necessary-condition count. Distinct spans cannot give equal labels, and top ceil(P/2)-1 lags must agree in every scalar-only collision. The P=5 experiment will give a sharp first discrepancy j=2.

## E. Growing split blocks and genuinely primitive normalization

For odd D, take all weight-s binary supports in {0,...,D}, 1<=s<=D, partition by parity of index sum, then balance by trimming the larger color while keeping two designated mixed edges (if needed choose sufficiently large D). Each color contains at least binomial(D-1,s-1) choices: choose common s-1 indices from 2..D and one index 0 or 1, giving opposite parity. Retain an adjacent-swap edge and an endpoint-swap edge 0 versus D with s-1 common indices inside {1,...,D-1}. Both are mixed because D is odd. These can be retained for n>=2 by including their endpoints before trimming.

Clear denominators with conj(gamma)^D. Every difference H has H(1)=0, so every Gaussian difference is divisible by gamma-conj(gamma). Translate by one point and divide by this Gaussian integer to produce actual integral coordinates. The adjacent-swap edge has normalized squared norm P^(D-1), while the endpoint-swap edge has span D and norm coprime to P by the valuation identity. Therefore the gcd of ALL normalized actual squared-distance labels is exactly one. The normalized physical radius is <=2s P^(D/2)/|gamma-conj(gamma)| and is far below P^D for large D. The chosen prime product is genuinely pair-dependent: the adjacent edge is divisible by every selected prime if D>1, the endpoint edge by none. Choose gamma as a product of Gaussian representatives of arbitrary distinct split primes from widely separated blocks with growing sum(log p/p) (classical divergence on split primes). Then gamma,conj(gamma) are coprime, gamma is primitive and has odd norm, and the family works at all such choices. If P>4s, B applies. This is a real balanced family outside independent sign cubes with growing weighted mass and no inflated common squared gcd, but fixed or very sparse s is obstructed; no asymptotic compression is claimed.

## F. Exact experiments planned and review scope

Compute full mixed scalar palettes (not only labels satisfying necessary modular tests) for constant-weight coupled index-parity masks at gamma=(2,1),(3,2),(4,1) and product of (2,1),(3,2),(6,1),(10,1). Compare to actual autocorrelation signatures. A small-prime scalar-only merger can evade exact decoding but must be examined across all mixed pairs, not only selected collision witnesses. Separate implementations will be preserved. Mathematical review of A–E checked reciprocal factors including nonmonic linear factors, content, all shifts and signs, the maximal pin possibly in either color, Gauss-lemma primitive coefficient, and normalized gcd witnesses. No external independent reviewer or local Lean available. This note does not assert an official checker result.
