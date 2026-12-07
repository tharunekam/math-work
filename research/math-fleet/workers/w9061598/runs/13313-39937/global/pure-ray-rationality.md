# Rational abundancy excludes an isolated infinite prime chain

This proof continues the uniform reciprocal-tail theorem for a sequence of hypothetical counterexamples with unbounded binary exponent. It applies even if there are escaping repeated exponents whenever only finitely many stable simple donors actually contribute to stable repeated marks. Bounded repeat exponents ensure that incidence condition.

For the limiting simple primes P, choose one simple odd divisor of p+1 whenever one is available; otherwise p is a bottom. Each vertex has at most one chosen successor above it, by the uniqueness of the supplier of a simple prime. All paths strictly decrease toward a bottom since p+1 is even. Hence P is the union of disjoint chains. Assume that there are finitely many bottoms. There are then finitely many chains. A nonchosen simple factor z of p+1 must be a maximal endpoint of one of the finite chains: if z had a chosen supplier higher up its own chain, source uniqueness would make that supplier equal p, contrary to z being unchosen. Each finite endpoint can be used at most once. Hence only finitely many simple donors contain an additional nonchosen simple factor. If the stable repeated valuations are finite, only finitely many donors can contain a repeated prime as well. Remove a finite prefix from every infinite ray. The remaining rays are pure and satisfy

    p_(i+1)+1 = 2^(v_i) p_i,  v_i≥1.

All finite chains and removed prefixes contribute positive rational factors. At least one ray is infinite because P is infinite.

## Every infinite pure prime ray has irrational abundancy

Fix one such ray. Put V_0=0 and V_(i+1)=V_i+v_i. Then

    p_i / 2^(V_i) = p_0 − sum_(1≤j≤i) 2^(−V_j).

Its strictly positive limit α is at least p_0−1, and

    product_(i≥1)(1+1/p_i) = p_0/α.

Assume α=A/B with A,B positive integers. The remainder
    r_i=B p_i−A2^(V_i)
is an integer between 1 and B. Indeed r_i/B equals the positive future digit sum sum_(j>i)2^(V_i−V_j), at most one. Its transition is
    r_(i+1)=2^(v_i)r_i−B.
The interval B<2^(v_i)r_i≤2B determines v_i uniquely from r_i. In the dyadic endpoint case r_i=B, this gives v_i=1 and r_(i+1)=B, so the all-ones expansion is included. There are finitely many possible states. Once a state repeats, every subsequent multiplier is periodic.

Let the period have h steps and start at index i. One period acts by a fixed affine map T(x)=2^L x−E on integers, with L>0. Modulo the odd prime p_i its linear coefficient is invertible, so T permutes the residue classes. The orbit beginning at the residue of p_i, which is zero, returns to zero after a positive number m of periods. The larger prime p_(i+mh) would then be divisible by p_i. This contradicts its strict increase. An explicit common return time is m=p_i(p_i−1): Fermat gives the identity linear part after p_i−1 iterations, and the remaining translation vanishes after p_i repetitions. This proves irrationality.

## What survives when several rays are present

If there are h≥1 infinite rays, let α_j be their normalized limits after the finite prefix removals. The limiting Euler identity, after removing finite rational factors, implies that the product of their abundancies is rational, equivalently product_j α_j is positive rational. None of the individual α_j is rational. Hence h cannot be one. For h≥3, a global product in the positive rationals does not imply pairwise relations. For h=2, the assertion is that the two factors' product belongs to the positive rationals, equivalently their classes are inverses modulo positive rational factors. This proof neither constructs prime rays with such a product nor proves that they cannot exist.

There is one unconditional further restriction for any finite h. Let product α_j=A/B. For arbitrary truncation indices i_j, put x_j=p_(j,i_j)/2^(V_(j,i_j)), S=sum V_(j,i_j), and N=min V_(j,i_j+1). The product of the x_j strictly exceeds A/B, since each truncated value strictly exceeds its limit. Because its denominator divides 2^S,

    1/(B 2^S) ≤ product x_j − product α_j
                ≤ C 2^(−N),
    C = 2 sum_j product_(l≠j) p_(l,0).

The upper bound telescopes the product, using x_j−α_j≤2^(1−V_(j,i_j+1)) and x_l≤p_(l,0). Thus N≤S+log₂(BC) for every tuple. Simultaneous gaps with N−S unbounded would exclude rationality even with several rays.

Accordingly, if all stable repeated valuations are finite, the registered counterexample sequence forces either infinitely many distinct stable Mersenne primes, or at least two disjoint eventually pure prime rays with the global rational-product and gap restrictions above. More generally, with only finitely many Mersenne bottoms and no such family of pure rays, at least one stable repeated prime must occur in infinitely many distinct stable simple p+1. Its exponent in the sequence then necessarily diverges. The forest implication and the present argument apply to the full registered bound on repeated primes, not merely ranks five and six. They do not establish that any of the three remaining possibilities can be realized.