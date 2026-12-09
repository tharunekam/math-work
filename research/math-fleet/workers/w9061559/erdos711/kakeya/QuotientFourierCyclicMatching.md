# Quotient projection and Fourier exclusion at the central cyclic cutoff

2026-12-08. Written proof with exact finite integer audit, not Lean or official stock acceptance. This resolves the *eventual near-saturation* problem for odd moduli, including arbitrarily small totient ratios. It does not resolve growing-length expansion or the Erdős 711(i) cash root.

Let K(M) be the least common positive length guaranteeing SDR for every family of distinct nonzero cyclic directions in Z/M. For t>1 let J(t)=max_{j unit mod t} min(j,t-j), and c(M)=min_{t|M,t>1}(M/t)J(t), as in DivisorStrataCyclicMatching.md.

**Theorem.** For every sufficiently large integer M, K(M)<=M-c(M). In particular, for every sufficiently large odd M, with p its least prime factor,

    K(M)=(M+M/p)/2.

The lower bound is the existing two-hole witness in DivisorStrataCyclicMatching.md. The same theorem gives eventual equality for 12|M and for 8|M with 3 not dividing M, by the lower witnesses in that note. Other even moduli are asserted to have the upper bound only. The threshold "sufficiently large" is not numerically specified; the finite certificate below independently covers every odd M from 3 through 99,999 except 105, which the previously archived exact central-pair checker covers.

## 1. Support and eligible unit Fourier estimate

Set ell=c(M), k=M-ell, u=phi(M). We have ell<=M/2. Consider the union A of any Hall subfamily, B its complement, h=|B|. Every proper-order row is saturated because its order is <=M/2. If no unit row is eligible, saturated-order compression (CyclicOrderCompression.md, section 3) proves Hall. If h<=1, Hall is automatic. Otherwise an eligible unit row lets us dilate by a unit and translate so B lies in [0,ell-1]. This preserves projection surjectivity and relabels directions bijectively.

For each unit d eligible to carry a k-row, d^{-1}B lies in a cyclic ell-term arc. Rotate the phases exp(2 pi i d^{-1}b/M) to center that arc at zero. Every cosine is nonnegative. If the mean cosine is >=1/4, then |hat(1_B)(d^{-1})|>=h/4. Otherwise cos(2 theta)=2 cos(theta)^2-1<=2 cos(theta)-1 gives a mean second-harmonic cosine <=-1/2, so |hat(1_B)(2d^{-1})|>=h/2. Here the Fourier transform is the unnormalized sum over B. Parseval gives sum_{j mod M}|hat(1_B)(j)|^2=Mh. Inversion permutes the units, and the map d->2d^{-1} has fibres at most 2. Therefore the number R of eligible unit directions satisfies

    R <= 24 M/h.                                               (1)

If ell<=M/3 the first cosine is always >=1/2, giving R<=4M/h; if ell<=M/4 it is >=1/sqrt(2), giving R<=2M/h. These are real Fourier inequalities; the companion checker tests their integer consequences by independent largest-gap enumeration, not numerical Fourier approximations.

## 2. Projection-surjectivity mass, with a partial-prime-power correction

Take any proper divisor q of M (q=1 is allowed). Let B_q be the projection of B modulo q and let S={g|q : B projects onto every residue mod g}. It is a downward-closed subset of the divisors of q and contains 1. For g not in S, the complement of B_q contains a whole coset of the subgroup of order q/g. Apply the saturated coset compression theorem to that complement. After compression it contains the entire exact-order class of order q/g for every such g, including the zero class if g=q. These classes are disjoint. Subtract their total size from q=sum_{g|q} phi(q/g), obtaining

    |B_q| <= W := sum_{g in S} phi(q/g).                         (2)

Because B is in an ell-term interval,

    h <= ceil(ell/q)|B_q|.                                      (3)

Let
    epsilon_q = sum_{p^e || q, p^(e+1)|M} 1/p^(e+1).
Only partially retained prime powers appear, not primes completely omitted from q. Direct factorization shows for every g|q

    phi(M/g) = (phi(M)/phi(q)) phi(q/g)
               * prod_{p^e || q, p^(e+1)|M, p^e|g}(1-1/p).

The normalized weights phi(q/g)/q factor independently over primes. The full-exponent cell p^e|g has mass 1/p^e in the p-coordinate, because its numerator is phi(1)=1 and the sum of the coordinate weights is p^e. Conditional on g in S, that mass is at most 1/p^e: fix the other coordinates; a nonempty fibre is an initial segment of exponents, and if it contains e it contains the entire fibre. Consequently

    sum_{g in S, p^e|g} phi(q/g) <= W/p^e.

Use prod(1-x_i)>=1-sum x_i in the preceding factorization and sum to deduce

    sum_{g in S} phi(M/g) >= (u/phi(q))(1-epsilon_q) W.         (4)

This relative loss estimate is important; an absolute error of order M epsilon_q would not suffice for all sublinear hole sizes. Every g in S with g>1 excludes all phi(M/g) directions of that gcd, since B meets every coset of their saturated subgroup. These strata are disjoint, and g<M by q<M. Let C_B be the number of excluded proper-order directions. Since g=1 contributes exactly u, (2)-(4) imply

    C_B + u >= a_q h,
    a_q=(u/phi(q))(1-epsilon_q)/ceil(ell/q),                    (5)

provided epsilon_q<=1 (otherwise the right side is nonpositive and (5) is automatic).

Combining (1) and (5), the total excluded nonzero directions obeys

    E+C_B >= a_q h - C M/h,                                   (6)

where E=u-R and C=24, or C=4 at ell<=M/3, C=2 at ell<=M/4. If this is >=h-1, the eligible directions number at most M-h=|A|. This suffices for Hall on every subfamily.

## 3. Uniform eventual bound, including low totient ratios

Choose z=floor(log(M)/16), for large M, and q=gcd(M,lcm(1,...,z)). The elementary Chebyshev bound log lcm(1,...,z)<=4 z log 2 follows by summing psi(2r)-psi(r)<=log binom(2r,r)<=2r log 2 over powers of two (each prime power in (r,2r] contributes to the binomial valuation). Hence q<=M^(1/4)<M.

Writing rho_tail=(u/M)/(phi(q)/q), all its prime factors omitted from q have p>z. Their reciprocal sum is at most log M/(z log z)=o(1), so rho_tail=1-o(1), uniformly. Every partial prime power in q has p^(e+1)>z. For p<=sqrt(z), its reciprocal is <1/z, and there are at most sqrt(z) such primes. For p>sqrt(z) use sum_{j>sqrt(z)} 1/j^2=O(1/sqrt(z)). Thus epsilon_q=O(z^(-1/2))=o(1). It follows that

    a_q >= (1-o(1)) M/(ell+q) >= 2-o(1).

For h>=M^(2/3), (6) is at least h for all sufficiently large M, uniformly, since M/h^2<=M^(-1/3).

For h<=M^(2/3) use a pair of holes and the exact central unit exclusion formula in CentralPairExclusions.md. If their difference has order t, at least u |J_t(ell)|/phi(t) units are excluded, where J_t(ell) is the set of unit indices with (M/t) min(j,t-j)>=ell. By the definition of c(M) this set is nonempty. Furthermore Mobius inversion gives

    |J_t(ell)|/phi(t) >= 1-2ell/M-2 tau(t)/phi(t).

The elementary bounds phi(M)=M^(1-o(1)), tau(t)/phi(t)=O(t^(-1/2)) suffice. For t<=M^(1/4), nonemptiness gives E>=u/M^(1/4)>M^(2/3) eventually. For t>M^(1/4), whenever 1-2ell/M>=1/log M the displayed estimate yields E>=u/(2 log M)>M^(2/3) eventually.

For odd M the earlier stratum theorem already handles 2u>=M-1. Otherwise its least prime p<=log M eventually: if all p>log M their reciprocal sum is <=1/log log M and the totient ratio tends to 1, a contradiction. For odd M, 1-2ell/M=1/p, giving the needed gap. For even M divisible by 4 or 6, ell<=M/4, giving the gap. For M=2 mod 4 with at least one odd prime <=log M, the explicit central cutoff gives 1-2ell/M=2/p, also enough. In the only remaining large even case M=2m with m odd and all its primes >log M, u/M=(1-o(1))/2, in particular u>=M/3 eventually. If B meets both parities, the gcd-2 stratum alone excludes phi(m)=u directions. If B has a single parity, its difference subgroup order T<=M/2; the earlier stratum estimate gives E>=2u(h-1)/(T-1)>=h-1 (when h>=2). This covers all small-hole cases and proves the uniform eventual upper bound. No quantitative effective threshold is extracted here, although the estimates are effective.

For odd M, ell=(M-M/p)/2. The earlier two-hole witness at length M-ell-1 removes 0,M/p. Every unit can place both holes in its complement, and every proper-order subgroup has at least three cosets, one avoiding both holes. Thus all M-1 nonzero directions have a row in M-2 sites, proving the sharp lower bound for every odd M.

## 4. Exact finite criterion and audit

Define the exact worst pair exclusion

    E_min=min_{t|M,t>1} [u-2(u/phi(t)) N_t(floor((ell*t-1)/M))],

where N_t(a)=#{1<=j<=a:gcd(j,t)=1}. For h<=E_min+1 the pair bound handles Hall. Set h0=E_min+2. If h0>ell, there are no other supports with an eligible unit. Otherwise choose a proper divisor q with a_q>1. The exact rational inequality

    (a_q-1) h0^2+h0 >= C M

suffices for every h>=h0 by monotonicity of the left side; use (6). This test never enumerates the subsets of [0,ell). The previous high-totient stratum criterion is also used.

The native Python checker check_projection_fourier.py uses only integer arithmetic and Fraction. It independently enumerates actual unit eligibility via cyclic gaps, checks the projection inequality for arbitrary small quotient supports, and checks the relative mass estimate, exact pair masks, sharp lower controls, and the finite sufficient criterion. It tests all 49,999 odd moduli 3<=M<=99,999. The high-totient criterion certifies 48,846; the new projection/Fourier criterion certifies 1,151; the one-hole case certifies 1; only M=105 is not certified by these tests (already covered by CentralPairExclusions.md's exhaustive mask certificate). In particular 1,123 low-totient odd moduli above 3,003 are newly certified. This is a mathematical certificate test, not exhaustive per-modulus support enumeration.

The exact finite audit is separate from the eventual analytic theorem. It does not certify the latter by testing large examples, does not establish the sharp formula for every odd M without an intervening finite-range argument, and does not improve the unrestricted n^(4/3)/(log(2n))^(1/3) written bound. The modular child concerns a modulus larger than n with progression length growing much more slowly than M; this near-saturation theorem does not meet its budget.
