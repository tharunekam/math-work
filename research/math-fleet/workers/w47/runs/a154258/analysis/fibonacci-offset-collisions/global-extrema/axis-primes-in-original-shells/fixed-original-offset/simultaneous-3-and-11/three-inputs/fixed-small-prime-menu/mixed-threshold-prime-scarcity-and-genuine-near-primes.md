# Quantitative scarcity of genuine bounded-shift prime witnesses, with a matching bounded-factor population

Use the original 28 square displacements D and prime-root ensemble of the adjacent joint-factor papers. Write L=log log x, T=log L, z=x^(1/L), and let d in S mark a value m²+d rough to z. The prime root satisfies x<m≤2x and m≡R mod Q, Q≤(log x)^700. Normalize by the actual count of prime roots in the ensemble, asymptotic to X V_Q(z). All constants below may depend on the finite displacement system and the fixed counts.

Fix a nonempty A⊆S of h displacements. For each d in A prescribe a nonnegative integer j_d. For one sufficiently small positive fixed c, depending only on these counts and the displacement system, the conditional proportion for which each m²+d has **exactly j_d distinct prime factors in (z,x^c]** is bounded above and below by positive constant multiples of

    L^(−h) (log L)^(Σ j_d).

The marked values remain squarefree and mutually coprime on a set with that same estimate. The same holds with all prior logarithmically shortened interval comparison conditions in the root's own square shell. The j_d primes of each value are actual, mutually distinct, and private to that displacement. Every other prime factor of that value exceeds x^c. Thus every specified value in this subpopulation has at most j_d + ceil(3/c) prime factors for large x. For j_d=0 the conditional proportion of prime roots at which the h selected original values are simultaneously rough to the positive power x^c is of order L^(−h).

For positive fixed k_d, the conditional proportion with ω(m²+d)≤k_d for every d in A is at most

    O( L^(−h) (log L)^(Σ(k_d−1)) ).

Here ω counts all distinct prime factors. In particular, the conditional probability that every designated m²+d is a genuine prime is O(L^(−h)). For S=D, the probability of a genuine original prime using a shift below 9,000 at **each** of the three original inputs m²+3, m²+11, m²+27 is O(L^−3). The three fixed menus consist of 6, 11 and 11 distinct displacements and do not overlap. Their 726 possible triples give a finite union bound. The underlying root class excludes every other such small-shift displacement. Primes coming from unrestricted larger Fibonacci shifts remain outside this finite-menu bound.

## A two-threshold sieve

At primes p≤z forbid all root classes of H_S, and at z<p≤x^c forbid just the roots for A. Let V_* denote the resulting product over p not dividing Q. For sufficiently large x every prime in the second band is coprime to Q, exceeds all fixed differences, and has disjoint root sets for the different quadratics. The fixed-character prime number theorem gives

    V_* / V_Q(z) = ∏_{z<p≤x^c}(1−ρ_A(p)/(p−1)) = (1+o(1))(cL)^(−h).

Indeed the sum of ρ_A(p)/(p−1) over this band is h log(cL)+o(1); the squared terms have vanishing sum. The sieve dimension is at most |S| with the same upper-product constant as for H_S at all primes. At level D₀=x^(1/3), the sieve parameter at the upper endpoint is 1/(3c). Choose c small enough that the fundamental-lemma upper and lower main terms are between, for example, 1/2 and 3/2 of V_*. This only requires fixed c. It works uniformly after omitting any finite set of assigned primes.

For each d select an unordered set of j_d primes in (z,x^c]. Choices for different d cannot share a prime. Let t be their product. At every assigned p require a nonzero root of its particular m²+d. Sieve all other primes exactly as above, removing the primes of t from the forbidden set. This counts the designated atom exactly once because the selected labels are unordered and every other band prime is forbidden at all h values. The main term, apart from the two fixed sieve constants, is

    X V_* Σ_distinct ∏_{p assigned to d} ρ_d(p)/(p−1−ρ_A(p)).

The unrestricted assignment sum is asymptotic to (log(cL))^(Σ j_d) / ∏ j_d!. For each d the prime harmonic sum is log(cL)+o(1); discarding diagonals costs at most O((1+log L)^(Σ j_d) Σ_{p>z}p^−2). The empty assignment gives exactly one. For fixed J=Σ j_d choose c also such that cJ<1/20. Then vt≤x^(1/3+cJ)<x^(2/5) for all sieve moduli v. As in the joint Poisson argument, after absolute values a given product vt carries at most a fixed divisor-power weight of splittings and root assignments. The previous weighted Bombieri–Vinogradov estimate at Qvt supplies an error O_K(x/(log x)^K) for arbitrary fixed K. This is negligible even relative to X V_Q(z)L^(−h), since Q and the sieve dimension cost only a fixed power of log x. Dividing completes both bounds.

The earlier square-divisor estimate for the marked values is O(x/z+x^(2/3)log x), and the bad-shell estimate allows an arbitrarily high fixed saving in log x. Both are negligible at the smaller scale just used. Pairwise coprimality follows from the fixed nonzero displacement differences and z-roughness. For the upper bound on total ω choose c also so small that c max k_d<1 and c Σ k_d<1/20. On the squarefree part, if at most k_d primes divide m²+d, at least one of them must exceed x^c, since otherwise m²+d≤x^(ck_d)<x for large x, in contradiction with m>x. Hence there are at most k_d−1 primes in the band. Sum the finitely many upper bounds for those atoms, and restore the negligible exceptional set. The claimed prime bound is the case k_d=1 for every d. The matching lower bound concerns bounded-factor values and requires no simultaneous primality assertion.

## Sources and scope

The exact root classes, local menu, square-divisor and same-shell estimates, and weighted progression bound are in 22ead9e12fa3c2c1a9a86d247e43afddea837951 and 1d8799c9e1e5ea9a2d2e757cb66a99bee5ad161b. The sieve comparison uses Kevin Ford, *Sieve Methods Lecture Notes*, Theorem 3.6, https://ford126.web.illinois.edu/sieve2023.pdf. This is an analytic theorem conditional on membership in an explicitly defined ensemble of prime roots. Its number-theoretic inputs are unconditional. It has no Lean kernel receipt.
