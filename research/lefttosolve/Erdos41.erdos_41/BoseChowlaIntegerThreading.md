# A logarithmic upper bound for integer sequences threaded through affine finite-field log lines

## Statement

Let A be an infinite set of distinct nonnegative integers. Suppose that for growing finite prefixes of A there are finite fields F_q, cubic extensions K, primitive elements g of K, and degree-three parameters θ such that an affine unit map on the cyclic exponent group sends the prefix injectively into log_g(θ+F_q) modulo q³−1. The field, characteristic, generator, parameter, unit multiplier and translation may change at every prefix.

Then |A∩[0,N]|=O_A(log(N+2)). In particular an increasing integer sequence a_n≤D n³ cannot have this property. No norm compatibility between templates is assumed. The same conclusion holds if each prefix lies in the union of a fixed number of output clouds uB+v, where B is a cubic logarithmic template and u may be any integer. Assignments to clouds may vary. Each infinite stabilized cloud must have growing moduli; injectivity on each finite-prefix assignment is a sufficient condition.

The mechanism uses only the affine-line condition and the fact that the multiplicative orders of the normalized generators dominate q−1. It applies equally to fixed extension degrees at least two. The result is a restriction on models for constructing integer sequences, not a theorem about arbitrary B3 sets.

## Passing from finite templates to equations

Translate A so it contains 0 and divide by the positive gcd d of its differences. Call the resulting set S; it contains 0 and has gcd one. This affine change preserves the distinction between logarithmic counting growth and power-law counting growth. Choose a positive r in S.

At a given stage, absorb the cyclic unit into the primitive generator and the additive translation into a common nonzero scalar. The powers x^a for normalized exponents a in the prefix then lie on one affine line over F_q, where x is the d-th power of a primitive generator. Its multiplicative order is at least (q³−1)/d. Since the prefix embedding is injective and the affine line has q points, q tends to infinity. Eventually x has order larger than q−1 and larger than r. Put y=x^q. We have y≠x, and y has the same order as x.

Differences of points on the affine line lie in one one-dimensional F_q vector space. Hence (x^a−1)/(x^r−1) belongs to F_q. Frobenius gives, for every fixed a in S at all sufficiently late stages,

    (y^a−1)(x^r−1) = (x^a−1)(y^r−1).                      (1)

For a fixed characteristic p, embed all finite fields under consideration in the countable algebraic closure k of F_p. For characteristics tending to infinity take the coefficient ring Z instead. The appropriate polynomial ring k[X,Y] or Z[X,Y] is countable. Pass to a diagonal subsequence on which every polynomial evaluation is either eventually always zero or eventually always nonzero. The polynomials eventually evaluating to zero form a prime ideal: a product eventually zero cannot have both factors eventually nonzero. Pass to the fraction field of the resulting domain, writing x,y for the two coordinate images. Equation (1) now holds simultaneously for all a in S. The elements x,y are distinct, nonzero, and have infinite multiplicative order since their stage orders tend to infinity.

Define C=(y^r−1)/(x^r−1), which is nonzero. If C=1 then (y/x)^a=1 for every a in S. A finite subset of S has gcd one, so y=x, a contradiction. Thus C≠1, and the equations take the form

    y^a − C x^a = 1−C  for every a in S.                     (2)

## Fixed characteristic

Both x and y are transcendental over k. Indeed any nonzero univariate polynomial over k has only finitely many roots, all nonzero roots having finite multiplicative order. None can realize our sequence of arguments of growing order. The polynomial in (1) is nonzero when a is positive and different from r: its mixed monomials of degrees (r,a) and (a,r) differ. Hence L=k(x,y) has transcendence degree one.

Write L^p for its subfield of p-th powers. We have [L:L^p]=p. To see this, take a transcendental u such as x and set D=[L:k(u)]<∞. The Frobenius isomorphism gives [L^p:k(u^p)]=D. The degree of L over k(u^p) is pD. Since k is perfect and x,y generate L, at least one of x,y lies outside L^p. Interchange their roles in (2) if needed and denote that element by X, with the other denoted Y. Normalize (2) to

    U X^a + V Y^a = 1,    U,V in L×.                         (3)

There is a derivation ∂ of L with ∂X=1 and kernel exactly L^p. Indeed 1,X,…,X^(p−1) form a basis over L^p; ordinary polynomial differentiation descends through X^p in L^p and has the claimed kernel.

For arbitrary nonzero coefficients U,V, at most 1+(p−1)k integers in [0,p^k) can satisfy (3). Prove this uniformly in U,V by induction on k, starting with the one-point interval. Write a=j+pb, 0≤j<p, and abbreviate A=UX^j and B=VY^j. A solution gives

    A X^(pb) + B Y^(pb) = 1,
    (∂A) X^(pb) + (∂B) Y^(pb) = 0.

If the derivative row is nonzero, an invertible coefficient matrix fixes X^(pb), so at most one b works. A singular matrix with nonzero derivative row has proportional rows and incompatible right sides. There is at most one j for which ∂A=0, because the logarithmic derivative of UX^j is ∂U/U+j/X. Thus at most one residue can have both derivatives zero. In that residue A and B are p-th powers; take p-th roots in (3) to obtain the same kind of equation in b with new nonzero coefficients. All other residues contribute at most p−1 exceptional exponents in total. If no residue allows recursion, their total is at most p. This gives the stated bound. The powers p^k in X^a+(1−X)^a=1 show that logarithmic order is attained for the abstract function-field recurrence.

Consequently any infinite integer set embedded along a fixed-characteristic subsequence satisfies the logarithmic bound after the normalization above.

## Growing characteristic

When the characteristics tend to infinity the quotient field constructed using Z has characteristic zero. Equation (2) describes zeros of a linear recurrence in a. The Skolem–Mahler–Lech theorem over characteristic-zero fields says that an infinite zero set includes a complete infinite arithmetic progression. On such a progression a=b+tj, t>0, the first three equations are a Vandermonde system with bases 1,x^t,y^t. Neither x^t nor y^t is one. If these bases are distinct, the system would force the three nonzero coefficients to vanish. If x^t=y^t, the j=0,1 equations force 1−C=0, again impossible. Thus no infinite S admits a subsequence of realizations in characteristics tending to infinity.

The characteristic-zero recurrence theorem used here is stated in H. Derksen, “A Skolem–Mahler–Lech theorem in positive characteristic and finite automata,” Inventiones Mathematicae 168 (2007), 175–224, Theorem 1.1, https://doi.org/10.1007/s00222-006-0031-0.

A sequence of characteristics either has a constant subsequence or an unbounded subsequence. The latter has just been excluded. The fixed-characteristic result therefore proves the theorem.

## Arbitrary integer multipliers on output clouds

Suppose a fixed prefix is covered by the cyclic image uB+v, with u allowed to be a nonunit and M=q³−1. Every covered integer is congruent to v modulo δ=gcd(u,M), so δ divides every difference in that prefix. For a fixed infinite set A, the gcd of its prefix differences eventually stabilizes at its positive final value d. Hence δ divides d at all sufficiently late stages. Pass to a subsequence on which δ is constant.

Fix a₀ in A, and choose one source logarithm ℓ_a for each covered integer at each stage. The congruence

    (a−a₀)/δ ≡ (u/δ)(ℓ_a−ℓ_a₀) modulo M/δ

can be inverted because u/δ is coprime to M/δ. Its inverse can be lifted to an integer η coprime to M: on primes dividing M but not M/δ, separately impose η≡1. At the original modulus M we obtain

    ℓ_a ≡ ℓ_a₀ + η (a−a₀)/δ + j_a M/δ modulo M,  0≤j_a<δ.

Pass to a diagonal subsequence for which each fixed integer's phase j_a stabilizes. On each of the at most δ phase classes the normalized integers (a−a₀)/δ therefore lie in an ordinary unit-affine template. Apply the preceding theorem separately to each infinite phase class and reassemble the finite union. This reduction concerns output clouds uB+v. Arbitrarily collapsing the input exponents by a nonunit before testing their membership is a different condition.

## Bounded covers and the cubic conjecture

If prefixes can be covered by at most L templates with L fixed, choose a label for each covered exponent and pass to a diagonal subsequence where the label of each fixed exponent stabilizes. Each infinite color class now has arbitrarily long injectively realized prefixes in individual templates. The preceding theorem, including the finite phase reduction for a nonunit output multiplier, applies to each such class after its own gcd normalization. A finite union of logarithmically bounded classes still has logarithmic counting growth.

For a_n≤D n³, the counting function through N is at least floor((N/D)^(1/3)) for large N. This contradicts the model bound. The argument does not assume, or establish, that arbitrary integer B3 rows can be covered by finitely many affine finite-field logarithmic templates.

There is also an unconditional finite consequence for injective covers. The greedy increasing integer B3 sequence has polynomial growth. At stage k, a forbidden larger term x must satisfy an equality between two triple sums with distinct numbers of x, so there are at most a constant times k⁵ possible x. The next term is at most the previous term plus O(k⁵), giving the sufficient estimate a_k=O(k⁶). Its counting function grows faster than logarithmically. Therefore, for each fixed L, some finite initial segment of this genuine B3 sequence admits no cover by L clouds that is injective on every assigned subset. FourPointCloudObstruction.md gives a separate explicit example with four points and L=1.
