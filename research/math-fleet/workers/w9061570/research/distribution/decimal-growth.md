# Decimal factor encoding has a Gaussian growth law and a sharp comparison exponent

Write C(n) for the decimal concatenation of the increasing prime factors of n and their exponents, as in A067599. All logarithms are natural except log10. For a uniformly sampled n between 2 and x, put L=log log x. Then

    (log10(C(n)/n) − (3/2)L) / sqrt((7/3)L)  ⇒  N(0,1).

In particular C(n)/n is (log n)^((3/2)log 10+o(1)) in natural density. Its fixed points form a set of natural density zero. More precisely, for each fixed K>0,

    #{2≤n≤x : C(n)≤Kn} = x (log x)^(−1+9/(100 log 10)+o(1)).

The logarithmic exponent describes an inequality. Existence or finiteness of an exact fixed point is a separate question.

## Reduction to a bounded strongly additive function

Let d(m) be decimal length and D(m)=10^d(m). The place width W(n)=∏_{p^a || n} D(p)D(a) obeys W(n)/10≤C(n)<W(n). Let

    h(p)=d(p)+1−log10 p=2−{log10 p},    H(n)=∑_{p|n} h(p).

The exact difference log10(C(n)/n)−H(n) is the sum of log10(C/W) and the corrections d(a)−1−(a−1)log10 p over repeated prime powers. For a≥2 the loss in absolute value is at most (a−1)(1+log10 p). Its average over n≤x is bounded uniformly by the convergent sum ∑_p (1+log10 p)∑_{a≥2}(a−1)/p^a. The leading correction is bounded by one.

For any bounded, piecewise continuously differentiable function g on a period, with bounded derivative and finitely many jumps, the classical prime number theorem with remainder π(t)=Li(t)+O(t/log³t) gives

    ∑_{p≤x} g({log10 p})/p = (∫₀¹g(u)du) log log x + O_g(1).

Indeed partial summation on decade [10^j,10^(j+1)) has error O_g(j^−3), including boundaries, as variation of g({log10 t})/t on that decade is O_g(10^−j). In the main integral substitute v=log10 t. Integration by parts against 1/v bounds the contribution of the mean-zero periodic function because its primitive is bounded. This also works on the final partial decade.

Apply the bounded strongly additive Erdős–Kac theorem to H. Its prime mean equals (3/2)L+O(1), and its variance normalization ∑h(p)^2/p equals (7/3)L+O(1) by the two unit-interval integrals. The uniform first-moment discrepancy divided by sqrt(L) tends to zero in probability. This proves the Gaussian assertion. An empirical variance with an O(1) remainder is not required. Replacing log log x by log log n in the density assertion costs o(1) in probability, since n≥x/log x except on a set of density zero.

## Upper bound for a bounded ratio

For 0<δ<1 write u(p)=10D(p)/p=10^h(p) and wδ(p)=u(p)^(−δ). The full multiplicative weight is

    Fδ(n)=(n/W(n))^δ,    Fδ(p^a)=(p^a/(D(p)D(a)))^δ.

If C(n)≤Kn then 1≤(10K)^δ Fδ(n). On squarefree numbers Fδ is the multiplicative squarefree weight w with w(p)=wδ(p); extend w by zero on other numbers. The prime mean formula gives ∑ w(p)/p=αδ L+Oδ(1), where

    αδ = (10^(−δ)−10^(−2δ))/(δ log 10).

For y≥2, ∑_{m≤y}w(m) ≪ y/log y · ∑_{m≤y}w(m)/m. To see this, multiply the left side by log y and split log y=log m+log(y/m). The log m term expands over p|m and is bounded by ∑_{l≤y}w(l)∑_{p≤y/l}w(p)log p ≪ y∑w(l)/l using Chebyshev's bound; the second term obeys the same estimate by log(y/m)≤y/m. The Euler product bounds the harmonic sum by Oδ((log y)^αδ).

Decompose n=d m, with d its exact powerful part, m squarefree and (d,m)=1. For any 0<η<(1−δ)/2, the sum of Fδ(d)/d^(1−η) over powerful d including one converges absolutely: at exponent a≥2 the local term is ≤p^(δ(a−1)−a(1−η)), whose first exponent is strictly below −1 and whose ratio is p^(δ−1+η). Terms with d>sqrt(x) contribute Oδ(x^(1−η/2)). For d≤sqrt(x), use the squarefree bound at x/d and sum Fδ(d)/d. Thus the count is Oδ,K(x(log x)^(−1+αδ)). Letting δ increase to one gives the asserted logarithmic upper exponent with α=9/(100 log 10).

## Matching lower bound

Define the squarefree product A(l)=∏_{p|l}u(p) and let β=∫₀¹ log(u)u^(−1) dt with u=10^(2−t). Explicitly β=2/25+α. Fix ε>0. Put Y=x^(1/L²) and P=(log x)^(β+3ε). Form random squarefree l using all primes p≤Y outside [P,2P], each selected independently with probability 1/(p u(p)+1). The unnormalized mass of an allowed l is 1/(l A(l)). The partition sum

    Z=∏(1+1/(p u(p)))=(log x)^(α+o(1)).

This follows from the prime mean formula, log log Y=L−2log L, and the bounded reciprocal-prime sum in [P,2P]. Under the normalized law, log A(l) has mean (β+o(1))L and variance O(L) by independence, bounded log u, and the same prime formula. Further, E[log l] ≪ ∑_{p≤Y} log p/p ≪ log Y. Chebyshev and Markov therefore give mass 1−o(1) to those l satisfying l≤x^(1/10) and (β−ε)L≤log A(l)≤(β+ε)L. Their ordinary harmonic mass ∑1/l is at least (log x)^(α+β−ε+o(1)) after undoing the factor 1/A(l).

For each such l, each prime p in [P,2P], and each prime r in (x/(2lp²), x/(lp²)], let n=l p² r. Uniformly for large x the prime number theorem supplies ≫x/(lp² log x) choices of r. Here r>Y and r>2P, while r exceeds every prime factor of l. The unique repeated prime is p, so every triple is recovered from n. The block width satisfies

    W(n)/n = A(l) u(r) · 10D(p)/p² < 10000 A(l)/p ≤ 10000(log x)^(−2ε).

This is ≤K eventually. The reciprocal prime-square sum over [P,2P] is ≫1/(P log P). The resulting lower bound is x(log x)^(−1+α−4ε+o(1)); sending ε to zero proves the comparison exponent. This proof does not use any hypothetical fixed point.

## Sources and finite replay

P. Erdős and M. Kac, “The Gaussian law of errors in the theory of additive number theoretic functions,” American Journal of Mathematics 62 (1940), 738–742. https://combinatorica.hu/~p_erdos/1940-12.pdf

For the classical prime number theorem remainder, see A. Kumchev, *The Distribution of Prime Numbers*, §1. https://tigerweb.towson.edu/akumchev/distributionofprimesnotes.pdf

Original sequence and sample C(24)=2331: https://oeis.org/A067599

Run `node decimal_distribution.mjs 1000000` to recover the attached finite comparison counts, direct prime/exponent decomposition, and empirical moment diagnostics. These finite checks are independent of the asymptotic argument. The analytic statements above are ordinary mathematical results.
