# Deterministic prime-order selectors with arbitrary core precision

Generation 10. Ordinary mathematics for OeisA308734.conjecture; no new Lean acceptance. Unlike a concentration assertion over residues, this is a uniform, pointwise statement about compatibility with an increasing set of inert primes, and a uniform lower bound for the corresponding conditional means. It does not prove global binary-norm support.

## 1. Statement

Use the physical rectangle and shapes in bilinear-pointwise.md: B,D comparable to log X, 1<=b<=B, 1<=d<=D, offsets s=u*9^b+v*25^d<=X^eta with fixed 0<eta<1/2, and (u,v) an admissible shape for the primitive phase r mod 8. Each u,v is in {1,4,16}. K is the size of the full multiset of offsets. Write ell=log log X, T=ell/12, and

    S(T)={p>3: p prime, p=3 mod 4, ord_p(9) is a prime <=T}.

Let 0<gamma<3 be fixed, y=ell^gamma, and choose the conductor

    W=8 * 3^e3 * prod_{p in S(T)} p^e_p
                * prod_{3<p<=y, p inert, p not in S(T)} p,

where e3>=3 and e_p>=1 are arbitrary integers subject only to log W=o(log X). The squarefree factor is disjoint from the other factors. All primes in S(T) are finite in number, and can exceed y. At bounded precisions, the conductor automatically meets the budget since sum_{p in S(T)} log p=O(T^2) and theta(y)<=3y.

**Theorem.** Uniformly for EVERY integer n of primitive phase, on EACH admissible shape there are at least

    c BD exp(-C T/(log T)^2)

physical cells (for large T) such that v_3(n-s) is exactly 0 or 2 and p does not divide n-s for all p in S(T). The valuation assertion concerns n in [X,2X), so residuals are positive; the congruence assertions alone hold for arbitrary integers. In particular these cells have no odd inert valuation at any of those primes, regardless of the chosen precisions. This is an unconditional local statement, not conditioned on a pre-existing soluble exponent cell.

Moreover the finite-conductor exact local support sum of prime-power-support-mean.md satisfies

    U_W(alpha) >= K exp(-o(ell))

uniformly for every primitive class alpha mod W. For each fixed delta>0, eventually the actual progression mean of H is >= c_delta (log X)^(3/2-delta). Thus the conservative center can tolerate arbitrary precision at 3 and a growing family of prime-order inert primes while retaining any fixed squarefree cutoff power gamma<3. The assertion does not apply to unrestricted high precision at the remaining core primes. All estimates are asymptotic; constants may depend on gamma and the fixed physical-rectangle parameters.

## 2. Exact selector for 3, then independent prime orders in b

Fix n and a shape. Discard b=1, so 9^b=0 mod 27. If n!=1 mod 3, n-v*25^d is a unit mod 3 for every d. In this case choose d=1 mod 9, just for uniform bookkeeping. If n=1 mod 3, choose the unique residue d mod 9 such that

    v*25^d = n-9 mod 27.

Indeed the subgroup of units that equal 1 mod 3 has nine elements; 25 has order nine mod 27 (25^3=19 mod 27, 25^9=1 mod 27), and v is in the subgroup. The selected d give n-s=9 mod 27, hence v_3(n-s)=2 exactly. In either case the number D' of selected d in [1,D] is >=D/18 for sufficiently large X. This selector is valid also on every representative of a class alpha modulo W since 27|W.

For an odd prime q<=T, write S_q={p in S(T): ord_p(9)=q}, a_q=|S_q|. For q=3, 9^3-1=728=8*7*13, hence a_3=1. For q>=5, each p in S_q divides 9^q-1, and since 9 is a square and p inert, q divides (p-1)/2, so p>=2q+1. Consequently

    a_q <= q log 9 / log(2q+1) < q.

The order is odd because it divides (p-1)/2. No exceptional lifting or Wieferich property is required. For each fixed d, a prime p in S_q forbids at most one residue b mod q: the equality u*9^b=n-v*25^d mod p has either no solution or exactly one residue class of b, since the order is q and u is invertible. The union of these forbidden residues still leaves a nonempty set A_{q,d} with size >= q-a_q.

Put L=prod_{3<=q<=T, q prime} q and rho_q=1-a_q/q>0, rho=prod rho_q. Since theta(T)<=3T, L<=exp(3T)=(log X)^(1/4). Take a consecutive interval of b starting at 2 of length B'=L floor((B-1)/L); it lies within [2,B] and B'>=(B-1)/2 eventually. CRT and the exact full periods give at least B' rho allowed b for each selected d. No claim that the selection of b is independent of d is needed. Thus there are >=D'B' rho allowed cells. At these cells 3 has valuation 0 or 2, and every prime in S(T) has valuation zero.

For large q, a_q/q<=log 9/log(2q+1)<=1/2, so -log rho_q<=2 log 9/log(2q+1). The finitely many other q have fixed positive rho_q. Split the sum over q<=T at sqrt(T). The lower part is O(sqrt(T)) and the upper part is O(pi(T)/log T)=O(T/(log T)^2), using the elementary Chebyshev prime count bound (also follows by splitting theta(T)<=3T at sqrt(T)). Hence

    rho >= exp(-C T/(log T)^2).

This proves the first assertion, and in particular rho=exp(-o(ell)). The same order grouping gives sum_{p in S(T)} log p<=log 9 sum_{q<=T}q=O(T^2).

## 3. Preserve collision control after selection

Use a probability measure on the selected cells of ONE shape: choose d uniformly among the D' allowed exponents; conditionally on d choose b uniformly among its allowed b in the full block of length B'. This measure has mass at most 1/(D'B' rho) at each cell. It is not asserted to be the uniform measure on the selected multiset.

Consider any other inert prime p>3 with p<=y. Put h=ord_p(9), j=ord_p(25), m=min(h,j). For any fixed d, and a prescribed residue b0 mod h, set g=gcd(h,L). A residue mod L is compatible with b0 iff its components at the primes q dividing g are the prescribed ones. If any of them is not allowed there are no compatible residues; otherwise their number is the product of |A_{q,d}| over q not dividing g. In each compatible residue mod L, the extra congruence mod h yields exactly one residue mod Lh/g and hence at most B'g/(Lh)+1 integers in the block. Divide by the exact total (B'/L)prod_q |A_{q,d}|. It follows that

    Pr(b=b0 mod h | d)
        <= (1/h + L/(g B')) prod_{q|g} q/|A_{q,d}|
        <= (2/h) F(h),
    F(h)=prod_{q|h, 3<=q<=T, q prime} rho_q^(-1).

For the second inequality use hL/B'<=1 eventually, uniformly for h<=y, because y is a power of ell and L<=(log X)^(1/4). No error term is multiplied by the total number of allowed residue tuples. The factor F(h) involves only primes dividing h, NOT all q<=T.

For every epsilon>0,

    F(h)<=C_epsilon h^epsilon,

uniformly in h and T: for sufficiently large q, -log rho_q<=epsilon log q, and the product of the distinct q|h divides h. The remaining small primes cost a fixed finite factor. Here and below take 0<epsilon<1.

The distribution of d mod j under the mod-9 condition has mass <=gcd(9,j)/j+1/D'<=27/j, using j<=y<=D and D'>=D/18. When n=0 mod p there are no collisions, since the sum of two nonzero squares cannot vanish at an inert prime. Otherwise the generation-4 two-base coset bound says the number N of pairs of residues mod (h,j) causing a collision satisfies

    N/(hj)<= f_p=6m^(-4/3)+p^(-3/4).

For each allowed d, conditional probability of any prescribed b residue is <=2 F(h)/h, so the total collision probability is <=54 F(h) N/(hj), even though A_{q,d} varies with the entire d. Also for a fixed d there is at most one b residue mod h causing a collision, hence the collision probability is <=2 F(h)/h. Combining the bounds and F(h)<=C_epsilon h^epsilon gives

    Pr(p|n-s) <= C'_epsilon h^epsilon min(1/h, f_p)
              <= C'_epsilon f_p^(1-epsilon)
              <= C''_epsilon (m^(-4(1-epsilon)/3)+p^(-3(1-epsilon)/4)).    (A)

The middle inequality follows by separating h<=1/f_p and h>=1/f_p (and is also valid if f_p>=1). The final inequality uses subadditivity of t^(1-epsilon) on the nonnegative reals. This step is important: replacing the full F(h) by a bound in the smaller order m would not be justified. The min bound gives the needed smaller-order dependence without assuming h and j comparable.

## 4. The uniformly positive conservative center at refined conductors

On this selected submultiset, the exact local weights w_{p,e} of prime-power-support-mean.md at p=3 and at all p in S(T) are 1+1/p, because the valuation is even and strictly below the precision. In particular they are at least 1. All remaining conductor primes are squarefree. At each such prime the weight is (1+1/p) exp(-log(p+1) * 1_{p|alpha-s}). Thus the product is at least exp(-J_s), where

    J_s=sum_{3<p<=y, p inert, p not in S(T), p|alpha-s} log(p+1).

Apply (A) to its expectation in the selected probability measure. The grouped-order budget from order-coset-conservative-baseline.md is sum_{m_p=k} log p<=k log225. With a=4(1-epsilon)/3 in (0,2), group the primes with m_p<=sqrt(y) and sum k^(1-a) up to sqrt(y); the contribution is O_epsilon(y^(1-a/2)). For m_p>sqrt(y), use theta(y)<=3y and m_p^(-a)<=y^(-a/2), giving the same bound. With b0=3(1-epsilon)/4 in (0,1), partial summation gives sum_{p<=y} log p * p^(-b0)=O_epsilon(y^(1-b0)). Since 1-b0=1/4+3epsilon/4<=1/3+2epsilon/3=1-a/2 and log(p+1)<=2log p,

    E[J_s] <= C_epsilon y^(1/3+2epsilon/3).

This is uniform in alpha and the shape. For the chosen gamma<3 take epsilon>0 so small that gamma(1/3+2epsilon/3)<1. The expected penalty is then o(ell). Jensen applied to exp(-J_s) gives E exp(-J_s)>=exp(-E J_s). Since each cell has probability at most 1/(D'B' rho), the **unweighted sum** of the local products on the full shape is at least

    D'B' rho * exp(-C_epsilon y^(1/3+2epsilon/3))
    >= c BD exp(-O(T/(log T)^2)-C_epsilon y^(1/3+2epsilon/3)).

The exponent is o(ell). Sum the shape bounds to obtain U_W(alpha)>=K exp(-o(ell)), absorbing the absolute constant. All weights are positive on the chosen cells, including at arbitrarily high precision in the selected primes; no averaging over n or CRT distribution of n was used.

By the exact progression mean theorem (1) in prime-power-support-mean.md, W<=X^(1/5) eventually follows from the conductor budget, and the relative error O((log(2W)/log X)^(1/5)) tends uniformly to zero. Thus the conditional progression mean of H is >= (2L_R+o(1)) K exp(-o(ell))/sqrt(log X), where L_R is the Landau-Ramanujan constant (not the exponent period L). Since K is comparable to (log X)^2, this proves the asserted scale for every fixed delta.

## 5. Scope and next step

This is a deterministic all-input local avoidance result for a growing family and removes the squarefree-precision restriction at 3 and at all inert primes whose order of 9 is prime <=(log log X)/12. It also retains a nearly cubic-loglog squarefree cutoff for all other core primes, uniformly in every class at the refined conductor. It is distinct from the prior conditional existence theorem for a soluble fixed finite system and from the generation-9 exceptional-fraction bound.

It does NOT control odd inert valuations at every remaining core prime, beyond the conductor, or establish a pointwise H(n)>0. Nor does it supply a central-box intersection, an effective root threshold or a finite bridge. In particular the proof gives a tradeoff (arbitrary fixed gamma<3, rather than exactly 3) to permit the larger exact-precision core. Further work could extend the deterministic selector to composite-order prime groups or incorporate this selected measure in a tail martingale without losing uniformity. The ultimate actual support lower-deviation theorem remains unproved. No complete root proof/disproof, new Lean acceptance, prize claim or upstream submission is made. All ten previously checked auxiliary declarations remain unchanged.
