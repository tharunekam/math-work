# The first possible shared prime on opposite sides of a covered interval

Fix a cutoff x>0, an interval length H≥2x, and a constant C>0. Let Δ be the least real D≥0 for which some prime p and positive integer m satisfy

    x < p ≤ x+D,       H < 2mp ≤ H+CD.

In the two-flank extension argument, two same-parity sites on opposite sides hit by the same new prime have precisely this kind of difference. Hence D<Δ rules out every such cross-flank hit. The converse requires the actual survivor positions. This result applies to any original interval, including one of length H=Y(x).

## Exact finite threshold

Put M=floor(H/(2x)), η=H/(2x)−M, t=H/(2M) and let P(v) be the least prime strictly larger than real v. For each positive m put

    q_m=P(max(x,H/(2m))),
    A_m=max(q_m−x,(2m q_m−H)/C).

Then Δ=min_{1≤m≤M+1} A_m. For fixed m both costs increase with p, and q_m is the smallest possible p. For m≥M+1 the first eligible prime is always P(x) and the second cost is nondecreasing with m. The minimum is attained even when x or H/(2m) is prime.

For M=1 this already uses two queries. When M≥2 put g=P(t)−t. It also suffices to use only m=M,M+1 whenever

    g ≤ (t/(M−1)) min(1,C/(2M)).

Indeed m<M gives q_m−x > t−x+t/(M−1). At m=M the two costs are t−x+g and 2Mg/C. Both are at most the preceding cutoff. A less restrictive sufficient condition uses the two separate inequalities g≤t/(M−1) and 2Mg/C≤t−x+t/(M−1).

For example x=105533, H=769551 and C=2 give the candidates below. The value 769551 is an explicit covered span used by the project. Here it is an input length, with no assumption that it is the exact maximum.

| m | q_m | q_m−x | 2m q_m−H |
|---:|---:|---:|---:|
| 1 | 384779 | 279246 | 7 |
| 2 | 192391 | 86858 | 13 |
| 3 | 128273 | 22740 | 87 |
| 4 | 105541 | 8 | 74777 |

The first possible shared label is 128273 at D=22740. At the exact input x=79, H=199 the corresponding threshold is D=22, p=101, m=1.

## Approximation and varying the length

Allowing real labels gives the infimum

    d=x min(η/M, 2(1−η)/C).

Indeed the infimal cost for m≤M is H/(2m)−x, and for m≥M+1 is (2mx−H)/C. Evaluating the actual primes at the two boundary multipliers gives, for every M≥1,

    0 ≤ Δ−d ≤ max(1,2(M+1)/C) max(P(t)−t,P(x)−x).

Baker, Harman and Pintz's theorem with exponent 21/40 gives P(v)−v=O(v^(21/40)). Their prime interval is left of its endpoint; apply the statement at v+2v^(21/40) to obtain the asserted forward gap with an absolute constant. Since x≤t<2x, both forward gaps are O(x^(21/40)). Thus the exact minimum uses just the two boundary queries uniformly for 1≤M≤x^(19/80−ε) at all sufficiently large x for fixed C,ε>0.

Choose H uniformly from [2Mx,2(M+1)x), keeping x,M fixed. Then η is uniform on [0,1). The graph of d/x has slopes 1/M and −2/C; its two branches together imply that Z₀=(M+C/2)d/x is exactly uniform on [0,1]. For Z=(M+C/2)Δ/x the Kolmogorov distance from this uniform distribution is O_C(M² x^(−19/40)). Indeed Z≥Z₀ and the preceding inequality gives a uniform bound on Z−Z₀. In particular EΔ=x/(2M+C)+O_C(M x^(21/40)). Uniform integer or odd-integer lengths in the same slab give the same CDF estimate with an additional O(1/x), by counting grid points in two intervals. The mean for these discrete lengths acquires at most an additional O_C(1). No averaging over genuine extremal lengths is assumed.

## A wider range for almost every cutoff

Fix ε>0, C>0 and B sufficiently large, and let 1≤M=M(X)≤X^(19/40−ε) be a fixed integer on [X,2X]. First choose real x uniformly there, then choose η uniformly and independently. For every prescribed A>0, outside a subset of relative measure O_A(log^(−A)X) of x, the conditional law in η has the following properties:

* Except for an O_A(log^(−A)X) fraction of η, equality Δ=min(A_M,A_(M+1)) holds.
* The conditional Kolmogorov distance of (M+C/2)Δ/x from Uniform[0,1] is O_(C,ε,A)(X^(−ε)+log^(−A)X).

For the proof use Jia's prime theorem with an exponent 1/20+ε′, where 0<ε′≤ε, and arbitrarily large exceptional-set log saving. The set of y∈[X,4X] having P(y)−y≫X^(1/20+ε′) has measure O_B(X log^(−B)X): use n=floor(y), on whose good interval the first integer prime bigger than n is also bigger than y, and split into two dyadic ranges. Conditional on η, the second threshold t=x(1+η/M) has density ≤1/X. Therefore either forward gap is exceptional with joint probability O_B(log^(−B)X). Markov in x, choosing B≥2A, gives the stated conditional exceptions. On the good set M²X^(1/20+ε′−1)≤X^(−ε), ensuring both the two-query criterion and the scale error. Bracketing by the known uniform CDF handles the exceptional η. These probabilistic claims concern uniformly varying candidate lengths; the actual choice H=Y(x) has its own phases. No average moment bound at this wider range is used.

## Sources and verification

* R. C. Baker, G. Harman and J. Pintz, *The difference between consecutive primes, II*, Proceedings of the London Mathematical Society 83 (2001), 532–562. [DOI](https://doi.org/10.1112/plms/83.3.532).
* Chaohua Jia, *Almost all short intervals containing prime numbers*, Acta Arithmetica 76 (1996), 21–84. The theorem on p. 21 gives exponent 1/20+ε and at most O_B(X log^(−B)X) exceptional integers. [Article](https://doi.org/10.4064/aa-76-1-21-84).
* The neighboring worker note on reciprocal prime labels supplies the geometric hypothesis on the two flanks. This note proves the threshold formula mathematically. The companion exact integer test compares it independently to enumerating all feasible prime labels and products on small instances. The two named analytic prime-distribution results are used as published.
