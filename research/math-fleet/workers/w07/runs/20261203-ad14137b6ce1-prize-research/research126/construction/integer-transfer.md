# What a polynomial construction would have to transfer

The polynomial obstructions give no lower bound uniform over specialized integer families. Given any positive integer n-set {a_i}, take F_i(T)=a_i+T. Its restricted sums are 2T+a_i+a_j, one symbolic direction for every distinct restricted integer sum. The original integer pair sums are recovered simultaneously at the chosen parameter T=0. Replacing T by T−b places that parameter at absolutely any integer b. A size threshold for t depending on coefficients cannot exclude the given integer instance. Dividing by the common specialized gcd only removes primes.

In the private-prime proof for a fixed family, the exceptional numerical primes include all divisors of resultants. For this pencil the resultants of forms 2T+s and 2T+s' are 2(s'−s), up to fixed scalar conventions. The integer question at t=0 permits all supporting primes to lie in the divisors of such differences. Multiple incidences at zero are exactly the coincidences among integer residue classes that need to be controlled. As the set A changes there is no available upper bound on the radical or the high prime powers in these differences. Counting finitely many bad t per fixed A does not limit the single chosen parameter. The arithmetic height obstruction in NONLINEAR.md shows any successful little-o construction must use superpolynomial primitive prime powers, so a blanket polynomial size bound for this resultant data would need independent proof.

## An elementary constructive specialization bound

The forward, upper-bound direction has a concrete sufficient condition. Suppose a candidate family supplies integer polynomials F₁,…,Fₙ taking distinct positive values throughout an interval of X consecutive integers [X,2X), X≥3. Factor every nonzero restricted sum in Z[T]. Let c be the number of distinct rational primes dividing the nonzero scalar contents of these sums. Let P be the product of all their distinct primitive nonconstant irreducible factors, each used only once. Put R=deg P and H=the sum of the absolute values of the coefficients of P. If R=0 the support at any allowed t is at most c. For R≥1 there is some integer t in this interval for which

    |support of the pair sums of {F_i(t)}|
        ≤ c + R (log log X + O(1)) + log H / log X,

with an absolute implied constant. Exponents of individual irreducible factors in restricted sums do not occur in this bound.

Indeed P is primitive by Gauss's lemma, hence nonzero modulo every rational prime and has at most R roots modulo p. If p≤X, averaging the event p∣P(t) over this interval gives probability ≤R(1/p+1/X). The sum over p≤X is at most R(log log X+O(1)) by the elementary Mertens bound for reciprocal primes. Any individual nonzero P(t) satisfies |P(t)|≤H(2X)^R. The number of its prime factors exceeding X is at most log H/log X+R log(2X)/log X. The claimed average upper bound follows. Positivity ensures the product does not vanish. Common gcd normalization cannot increase the support.

For example, a sequence of proposed families with bounded successive ratios of vertex counts would suffice if it supplied intervals with

    c + R (1+log log X) + log H/log X = o(n/log n).

The same condition for every large n suffices directly. Bounded successive ratios permit interpolation by subsets. One can arrange eventual positivity for an algebraic candidate positive at a rational point by approaching that point along T=t₀+1/X and clearing all denominators, but this requires recomputing the actual contents, P, H and R after the substitution.

This criterion identifies arithmetic data to control and replaces an unsupported claim about “few polynomial factors specialize to few primes.” It does not produce the required families. There is no certified small-radical-degree polynomial family here outside the structural obstructions. Alternatively a construction could deliberately choose an exceptional parameter at which many large specialized factors share a small explicit numerical prime set. Such an approach has to prove an exact divisibility identity or bound the remaining cofactors. CRT alone supplies prescribed divisors while leaving those cofactors uncontrolled.
