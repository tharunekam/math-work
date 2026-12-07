# Fresh primes that hit both ends of an inherited maximal interval

Let H=Y(x). Fix any old covering classes through x for [1,H]. Add all r primes in (x,x+D], with D=o(x). Both old exterior sites, 0 and H+1, survive. On a left arm of L sites immediately preceding 1 and a right arm of R sites immediately following H, let T(L,R) count the old survivors.

For every fixed C,ε>0, uniformly when (log x)^(1+ε)≤D=o(x) and L+R≤CD, the following assertions hold.

* If T(L,R)≤r, all the old survivors can be assigned to distinct fresh primes. The entire extended interval is covered with every old class preserved.
* If such an extension is possible, T(L,R)≤r+o(D/log x). In particular, the budget of one survivor per fresh prime is sharp to a relative o(1) in survivor count whenever r is comparable to D/log x. This includes every range D≥x^(7/12+η) by Huxley's prime number theorem in short intervals.

The error is measured in survivors. The distance between successive survivors can vary. The conclusion applies to every original maximizing phase individually. A new maximizing phase at x+D may replace its old classes.

## A finite capacity bound

All old survivors have one parity because the old row at 2 is fixed. Eventually each arm has length less than x. Each fresh prime q can hit at most one site of either arm. If it hits sites on both sides, their positive separation lies in (H,H+L+R] and is divisible by 2q. Let K count the primes in (x,x+D] for which an integer m satisfies

    H < 2mq ≤ H+CD.

Each fresh prime contributes at most one survivor, with at most one extra hit on each of these K primes. Thus T(L,R)≤r+K. The exact finite modular and counting steps are proved in TwoArmCapacity.lean. The original warning-as-error 4.33.1 gate accepted both declarations; see two-arm-native.json.

## Short bands

Write U=H/x and let log_j denote the j-fold iterated logarithm. The published covering lower bound of Ford, Green, Konyagin, Maynard and Tao gives U≫log x·log_3 x/log_2 x. The quadratic estimate on Jacobsthal's function (or its stronger iterated-logarithmic version) gives U≪x/log²x after the prime number theorem. Both bounds concern the genuine covering function. Only the stated upper and lower estimates enter here.

For each q counted by K there is an integer m in the real interval

    H/[2(x+D)] < m ≤ (H+CD)/(2x).

These m have size comparable to U. The interval contains O_C(1+UD/x) integers since U tends to infinity. For each m the second factor q is confined to an interval of length O_C(D/U). Hence K≪_C(1+UD/x)(1+D/U).

Suppose D≤x/log²x. Reduce ε to at most 1 if necessary. If U≥log^(1+ε/2)x, every term of this last product is o(D/log x). After division by D/log x their bounds are proportional to log x/D, U log x/x, log x/U and D log x/x. If U<log^(1+ε/2)x, there are O_C(1) candidate values of m, and D/U≥log^(ε/2)x. The elementary uniform Brun–Titchmarsh upper bound for a short prime interval yields K≪_{C,ε} D/[U log(D/U)]. Enlarging each possible interval to this length handles rounding and the constant C, including a very small fixed C. The ratio to D/log x tends to zero by the FGKMT lower bound and log(D/U)≥(ε/2)log_2 x.

## Longer bands

For x/log²x≤D=o(x), keep the above multiplier interval I and count the multiset of second factors n of pairs (m,n) with m∈I and H<2mn≤H+CD. Every such n is comparable to x. Dropping the condition x<n≤x+D enlarges the set being sieved. For a squarefree d the count with d dividing n is

    A_d = Σ_{m∈I} ( floor((H+CD)/(2dm)) − floor(H/(2dm)) ).

Consequently A_d=X_0/d+R_d, where X_0=(CD/2)Σ_{m∈I}1/m≪_C D(D/x+1/U). The half-open lower bound handles exact products directly.

Here is an explicit estimate for the two floor errors. For consecutive positive integers m∈I contained in [M,2M] and V comparable to H/d, let ψ(t)={t}−1/2. If M≤V^(1/3), the trivial estimate bounds the sum of ψ(V/m). Otherwise use the Erdős–Turán discrepancy inequality (or Vaaler's majorants) with frequency cutoff K_0 comparable to M/V^(1/3). The bound for the incomplete sum is

    O(M/K_0 + Σ_{1≤h≤K_0} |Σ_{m∈I} exp(2πihV/m)|/h).

This form for ψ follows by integrating the discrepancy bound over the fractional-part threshold. It includes integer endpoints. Van der Corput's second-derivative bound on this same interval gives

    |Σ exp(2πihV/m)| ≪ (hV/M)^(1/2) + M^(3/2)/(hV)^(1/2).

The first bound follows from f''(m) comparable to hV/M³ and the interval length at most M. Summation gives O(V^(1/3)+M^(3/2)/V^(1/2)+1). A bounded number of dyadic ranges suffices for I. Using M comparable to U and H≪x² gives

    |R_d| ≪_C (H/d)^(1/3) + √(dx) + 1.

Apply the dimension-one Selberg upper sieve to the second factor with sieve level x^(1/10) (for example a sifting parameter x^(1/20)). The main term is O(X_0/log x) since the local density is 1/d. The standard summed remainder with coefficients bounded by 3^ω(d) is o(D/log x). Indeed 3^ω(d)≪_η d^η, and summing the three displayed errors through x^(1/10) gives exponents at most 2/3+1/15, 1/2+3/20, and 1/10, apart from an arbitrarily small fixed addition. All are below 1 whereas D≥x/log²x. Since a prime n comparable to x survives this small-prime sieve,

    K ≪_C (D/log x)(D/x+1/U) + o(D/log x) = o(D/log x).

The two ranges prove the asserted absolute error. The analytic bounds in this section are paper deductions. The finite stock-counting implication is the independently compiled part. François Brunel's earlier one-point transfer and W388's TwoFlankTransfer.md concern the lower direction; this upper estimate measures the available gains from pairing opposite-arm survivors. No priority assertion is made.

## Sources

* Kevin Ford, Ben Green, Sergei Konyagin, James Maynard and Terence Tao, “Long gaps between primes,” JAMS 31 (2018), arXiv:1412.5029, covering proposition. https://arxiv.org/abs/1412.5029
* OpenAI, “A quadratic bound for Jacobsthal's function,” 2026, Theorem 1.1. https://github.com/openai/math/tree/main/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026
* S. W. Graham and G. Kolesnik, Van der Corput's Method of Exponential Sums, Theorem 2.2. https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf
* Noam D. Elkies, Math 229, notes on Selberg's upper sieve and its remainder. https://people.math.harvard.edu/~elkies/M229.22/sieve.pdf
* S. Lou and Q. Yao, “The number of primes in a short interval,” Hardy–Ramanujan Journal 16 (1993), discussion of Huxley on page 1. https://hrj.episciences.org/127/pdf
