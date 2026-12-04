# Uniform growing-window sparsity and actual predecessor failures for linear attaining records

This is isolated support for w13, root still UNSOLVED. It addresses the low-exponent and linear-cofactor gap left by the previous residual-offset work. Unlike the earlier fixed-J estimate in analysis/CONSTRUCTIVE_TAIL_AND_PREFIX_COUNTS.md, the window length here grows as a power of log X; truncation parameters and CRT errors are controlled uniformly. No root proof or lower bound for true survivors is asserted.

## Theorem: uniform stretched-exponential sparsity on arithmetic progressions

All logs here are natural. Fix 0<alpha<log(2)/(1+log(2)) and a fixed C>0. Let X tend to infinity through positive integers, J=floor((log X)^alpha), and let A be any positive integer with log A <= (log X)^C. B may be any integer. Among the X parameters x=1,...,X, count those n=A x+B>2J satisfying

    tau(n-j) <= j+2  for every J<j<=2J.

There is c=c(alpha)>0 such that, uniformly in A,B (for sufficiently large X depending on alpha,C), the count is at most

    X exp(-c J log log X).

This covers every Good endpoint in an arbitrary interval of length X, and every actual strict attaining record r=n-k with 0<k<=J and score r=n+2, without requiring any successor conditions: all the displayed predecessors precede r, so strictness implies the stronger tau(n-j)<=j+1. The same argument applies for a translated parameter interval, absorbed into B.

Proof. Put L=log X and ell=log L. Choose t in (0,1) sufficiently small that

    delta = t(1-alpha) - [-log(1-t)] alpha/log(2) > 0.

Such t exists because -log(1-t)/t tends to one as t tends to zero, and alpha is below the stated threshold. Let s=-log(1-t), h be the least even integer >=100 J ell, and z=floor(X^(1/(4h))). Then h=O(J ell), log log z=(1-alpha)ell-O(log ell), and z>2J eventually. Use primes P={p:2J<p<=z, p not dividing A}; for each x mark p when A x+B is congruent modulo p to one of J+1,...,2J. Let R(x) count the marked primes. Each marked prime divides exactly one of the J positive predecessors at a candidate. Since 2^omega(m)<=tau(m), every counted parameter satisfies

    R(x) <= J log(2J+2)/log(2) = H.

Its indicator is therefore <= exp(sH)(1-t)^R(x).

For any subset S of q primes in P, put D=product S. There are exactly J^q residue classes of x mod D where all S are marked, by invertibility of A and CRT; each contributes X/D with absolute error <=1. Thus their proportion is J^q/D plus an error of absolute value <=J^q/X. Even-order Bonferroni gives

    (1-t)^R <= sum_{q=0}^h (-t)^q binom(R,q).

For instance this follows from Taylor's theorem applied to (1-t)^R (exact if h>=R), since h+1 is odd and the remainder is nonpositive. Summing over x and all subsets, then extending the independent main term to its full product, gives

    mean_x (1-t)^R(x)
      <= product_{p in P}(1-tJ/p)
       + (h+1)(Jz)^h/X
       + sum_{q>h} Lambda^q/q!,
    Lambda=t J sum_{p in P}1/p.

The CRT error uses at most z^q subsets for each q; the tail inequality follows by expanding powers of the sum and keeping the q! permutations of each distinct subset.

We need the elementary prime reciprocal bounds
    log log y-O(1) <= sum_{p<=y}1/p <= e log(1+log y).
For the first, the finite Euler product of (1-1/p)^(-1) dominates the harmonic sum through y, and higher terms in its logarithm sum to an absolute constant. For the second take s0=1+1/log y, use 1/p<=e p^(-s0), and bound sum_p p^(-s0)<=log zeta(s0)<=log(1+1/(s0-1)) by the Euler product and integral test.

The removed primes <=2J have reciprocal sum O(log ell). To bound the additional removal p|A, split at L^(C+1). The small-prime reciprocal sum is O_C(log ell), by the upper bound just given; the large-prime part is <=(log A/log 2)/L^(C+1)=O(1/L). Therefore

    Lambda >= t J ((1-alpha)ell-O_C(log ell)),
    Lambda <= e t J (ell+O(1)).

Now product <=exp(-Lambda), and exp(sH) times this product is at most exp(-delta J ell+O_C(J log ell)) because log(2J+2)=alpha ell+O(1). The factorial bound q!>=(q/e)^q gives sum_{q>h} Lambda^q/q!<=2^(-h) eventually, since h>=2e Lambda. Also sH=O(J ell), and our chosen small t may be assumed <=1/2, so sH<=J(alpha ell+O(1)); this ensures the multiplied factorial tail is exponentially smaller than exp(-delta J ell/2). The CRT error before multiplication is bounded by

    exp(-3L/4 + h log J + log(h+1)),

because z^h<=X^(1/4). Here h log J=O(L^alpha ell^2)=o(L), and sH=o(L). The multiplied CRT error is therefore exp(-Omega(L)), negligible compared with exp(-delta J ell/2). Summing the three terms proves the theorem with, for example, c=delta/4 for sufficiently large X. No prime distribution estimate stronger than the elementary reciprocal bounds was used, and the constants in the asymptotic are not claimed to be numerically optimized.

## Application: actual earlier strict excess for almost every prime in the fixed-modulus gap-six and gap-eight constructions

Fix ANY finite paired-divisor test modulus M, enlarge it to a multiple L0 of W as needed. For gap six take p=-1 mod L0/6, p prime>3, n=6(p+1), r=6p. Then tau(r)=8 and score r=n+2. The earlier support proof shows for all shifts j, gcd(n-j,L0)|j and 2 tau(j)<=j+2, with strict inequality when j>6. Hence all such fixed paired tests pass even at earlier indices.

For gap eight use the earlier linear-gap-eight construction: enlarge L0 to 2^b U with b>=6, U odd and W|L0, impose p=-1 mod 2^(b-4), 2p=-1 mod U. These are reduced residue classes. Set n=16p+8, r=16p. Then tau(r)=10 and score r=n+2. The earlier all-shift bound 2 tau(2^v2(j+8) oddpart(j))<=j+2 (strict j>8) gives the same fixed-modulus property, with no need to repeat its proof.

For either construction, take primes p in the selected fixed reduced class in [Y,2Y]. The prime number theorem for arithmetic progressions gives asymptotically Y/(phi(q) log Y) such primes, where q is the fixed modulus of the class. Apply the theorem above with x=p-Y+1 (round Y to an integer), X=Y+1, and A=6 or 16; B absorbs Y and the constant term. At most X exp(-c J log log X) of ALL integer parameters pass the window. This is o(Y/log Y), so all but an o(1) fraction of the primes in the class fail at some J<j<=2J. For Y large, j>8 and n-j<r; actual failure means tau(n-j)>j+2, hence score(n-j)>score(r). In particular these exact attaining indices fail even strict-record status, because of a genuine earlier STRICT excess, not merely a later endpoint failure. The failing shift is within a polylogarithmic distance, and the fixed paired-divisor test is strictly below the tie there. This holds for every fixed test modulus and yields infinitely many genuine earlier excesses in both low-exponent families. The fixed-modulus prime theorem is a classical established result (see https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf, section 2); no conjectural simultaneous prime tuples are used.

The assertion is almost-everywhere, NOT a universal exclusion of any surviving exact gap class. A rare exceptional prime parameter could still provide a root witness. This count cannot prove nonexistence or supply a lower bound for global tail survival. It improves the available quantitative obstruction and localizes actual earlier failures without repeating low-range scans. To close the root still requires ruling out all exceptional parameters or finding one that meets every budget.

## Engineering

The discrete CRT/Bonferroni and indicator inequalities were independently replayed using exact rational Python arithmetic and integer-scaled JavaScript arithmetic: 861 pointwise Bonferroni checks, 135 affine cases, 5400 subset-count comparisons, 61830 pointwise indicator checks. These are sanity checks of finite inequalities, not evidence for the asymptotic by sampling. Lean source formalizes the window score transfer and deterministic hit-budget statement conditional on finite prime-count certificates; it is a draft, not compiled. No local lean/lake or accessible git checkout; no CI modifications outside the support scope. No independent subagent tool available. Earlier fixed-modulus and residue-offset packets remain preserved.
