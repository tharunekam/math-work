# Many prime residuals in short intervals below individual inputs

Fix a supported input class r modulo M and a valid seed (s,t) as in FIXED-SQUARE-CLUSTERS.md. Here the progression, the seed and the squared index t stay fixed. All implicit constants can depend on this data. Write L = log X.

* For at least X exp(−O(L^(1/10) log L)) inputs n≡r (mod M) in [X,2X], at least c log log X distinct primes in [n−exp(O(L^(1/5))),n] represent n with the **same squared index t**.
* For at least X exp(−O((log L)^(5/3))) such inputs there are at least c log log log X **consecutive primes** in [n−exp(O((log L)^(2/3))),n], each representing n with the same t. This interval has width (log X)^o(1).

These are lower bounds for rich inputs, compatible with exceptional integers. The second conclusion refers to consecutive primes in the full prime sequence. It uses the extra consecutive-prime clause of the stated sieve theorem.

## Thinning the shifts without increasing the Fibonacci period

Let T be a Fibonacci period modulo 2M, fixed independently of the desired tuple size k. The k² indices s+iT for 0≤i<k² give strictly increasing shifts x_i = F_(s+iT)+F_t². All retain parity and agree modulo M with x_0. The largest is at most exp(O(k²)). For each prime p≤k not dividing M, remove a least-occupied residue modulo p among the current shifts. At least (1−1/p) of the shifts survive that step. The product over the selected primes is at least the product over **all** integers d=2,…,k of (1−1/d), namely 1/k. Hence at least k survive. Take any k.

Let C be the first integer above the largest selected shift congruent to r modulo M. All the positive intercepts b_i=C−x_i are bounded by exp(O(k²)) and are in the same reduced class a modulo M. The forms Mh+b_i are admissible. A prime dividing M divides none of these forms. For p≤k coprime to M the deleted class provides an input avoiding all shifts. For p>k coprime to M a union of k single residues cannot exhaust all p parameter classes. The small JavaScript reproducer gives the retained indices and thinning counts for arbitrary numerical examples; the cardinality argument holds for every k.

## Uniformity in Maynard's sieve

Apply Theorem 3.1 of J. Maynard, *Dense clusters of primes in subsets*, with parameter x asymptotic to X/M, A the positive integers, P all primes, theta=1/3, and with a fixed positive coefficient-growth parameter (for instance 1). The proof of Theorem 3.2, equation (6.15) and the following distribution estimates remove an exceptional prime factor B and give error O(x exp(−c sqrt(log x))). For a fixed primitive progression Mh+a the same setup is given explicitly in the proof of Theorem 3.3, where B can be selected coprime to M. In both cases B/ϕ(B)=1+o(1). For fixed M the prime number theorem in progressions gives the required normalized mean, so any fixed δ<1 works for large x.

To see uniformity as the Fibonacci shifts grow, normalize 1≤a≤M and write each form as M(h+u_i)+a with 0≤u_i=O(exp(O(k²))). Translating the parameter interval by u_i changes a fixed class modulo q at its two ends by at most 2(u_i/q+1) counts. The total prime count changes by O(u_i), which contributes O(u_i sum_(q≤x^(1/3))1/ϕ_L(q)) to the sum of expected values. Here ϕ_L(q)=ϕ(Mq)/ϕ(M)≥ϕ(q) and the sum of 1/ϕ(q) is O((log x)²); the crude polylogarithmic estimate suffices. Together the changes are O(x^(1/3)+u_i(log x)²). For either choice of k below, this is dominated by x exp(−c' sqrt(log x)). The resulting distribution error is smaller than x/(log x)^(100k²+1). The other distribution hypotheses count integers and are immediate. This avoids treating a fixed-k Bombieri–Vinogradov error constant as uniform in k.

Set k=floor((log x)^(1/10)) for the first assertion. Theorem 3.1 gives ≫ x/((log x)^k exp(O(k))) inputs with ≫log k prime values. The retained shifts lie below exp(O((log x)^(1/5))). For the second assertion set k=floor((log log x)^(1/3)). The intercepts are exp(O((log log x)^(2/3))) ≤ (log x)/k² for all sufficiently large x; thus the equal-slope consecutive-primes clause applies. Its denominator has the additional factor exp(O(k^5)), producing the stated bound. In both cases n=Mh+C is one-to-one. Replacing the shifted interval by [X,2X], using x=floor(X/M), loses O(C+M) endpoints, negligible compared with either lower bound.

Source: https://doi.org/10.1112/S0010437X16007296 (Theorem 3.1 and the proofs of Theorems 3.2–3.3). This argument uses the published analytic theorem. The original universal representation for n>300 remains open.

## Related work

The log-log lower bound for a limsup of prime-plus-shift representation counts also follows from the general theorem of Y.-G. Chen and Y. Ding, *Quantitative results of the Romanov type representation functions*, Q. J. Math. 74 (2023), 1331–1359. For our fixed class, use the increasing positive shifts x_i−r (discard finitely many early values), all coprime to M, and constant coefficient M. Their counting function dominates a fixed positive power of log x. The direct Maynard argument above also tracks the dyadic number of inputs, the location of the prime residuals, and the consecutive-prime variant. https://doi.org/10.1093/qmath/haad022
