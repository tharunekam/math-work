# Small odd divisors required by the full positive terminal mass

Fix 0<x<1. For squarefree m with R_m=φ(m)/m>x write T=1/(R_m−x), h=log m/log T and V_j=T h^j/[m(log T)^2], j fixed. Let F be the part of m consisting of 2 if present and all odd Fermat-prime factors. Its ratio R_F is attached to the actual terminal. Write d=odd(φ(m)). For Y≥3 set

    A_Y(d)=∏_(odd primes ℓ|d, ℓ≤Y) (1−1/ℓ)^(-1).

Write d_Y=∏_(ℓ∈S)ℓ^vℓ(d) for the part of d on these primes, where S={odd ℓ|d:ℓ≤Y}, and σ_(−1)(d_Y)=Σ_(v|d_Y)1/v. There is an absolute constant K for which the following holds. Fix C≥1, L=log T and Y=(log L)^C. Every large label with log m≤L² satisfies, uniformly in m,

    log(R_F/R_m) ≤ σ_(−1)(d_Y)−1 + (K/C+o_C(1)) A_Y(d).                         (1)

No restriction is placed on the magnitude of d, its number of prime factors, their exponents, or the number of ordinary primes in m. The true eligible V_j mass of the omitted log m>L² is absolutely summable for EVERY real x. This theorem concerns the actual totients and prime supports and requires no local-density hypothesis.

Here A_Y(d)≤ζ(2) σ_(−1)(d_Y) by the finite geometric sum at each prime, so (1) detects the actual small-prime exponents as well as their support. For example, for any δ>0 choose C sufficiently large depending on δ. Then the complete original eligible mass of terminals obeying BOTH

    log(R_F/x)≥δ,           σ_(−1)(d_Y)≤1+δ/2               (2)

is finite. This includes all genuinely deep last-prime offsets in the stated sector, with arbitrary rank, size, height and defect. These actual records can be discarded at a derivative candidate without debiting any part of the registered continuous model. The same applies to U by adding its two moments. Formula (1) is also valid with any fixed ε>0 in place of K/C by increasing C. No assertion of existence of a derivative candidate is used in establishing it.

The compact set of all products R_F allowing an infinite subset of the actual Fermat primes and an optional factor 2 has Hausdorff dimension zero: the first j binary indices have ≤2^(j+1) possible prefixes, and every remaining Euler-product tail lies in an interval of length O(2^(−2^j)). If x is outside this compact set, R_F≥R_m>x gives a fixed positive δ in the first condition of (2), uniformly over all positive labels. This includes every rational x without a finite or cofinite pure-Fermat representation, by the preceding rational-centres-one-unrestricted-nonfermat-prime.md. At such x the odd prime divisors up to a DOUBLE-logarithmic power must carry a fixed positive reciprocal sum on all but finite terminal mass, since log A_Y(d)≤(3/2)Σ_(ℓ|d,3≤ℓ≤Y)1/ℓ. For x<1/4 use the explicit R_F≥1/4, requiring no compact-set classification.

For every positive x<1/4, and each η>0, C may in particular be chosen so that except for finite true mass

    σ_(−1)(d_Y) ≥ 1+log(1/(4x))−η.

If the right side exceeds the product of (1−1/ℓ)^(-1) over the k smallest odd primes, at least k+1 distinct odd primes up to Y must divide the actual totient. The criterion on R_F in (2) remains valid also when x itself belongs to the compact set. The statement does not remove the remaining labels with the required small odd divisors.

## A uniform shifted-prime upper in reciprocal weight

For any set S of allowed odd primes ≤Y define A(S)=∏_(ℓ∈S)(1−1/ℓ)^(-1). In a dyad P<p≤2P, P≥Y/2, primes p for which p−1 avoids ALL odd ℓ≤Y outside S satisfy

    #p ≪ A(S) P/[log P log Y].                                              (3)

For completeness use the two-residue Selberg upper in shifted-common-divisor-law-for-short-successors.md, formulas (6)–(7), with interval length P, forced modulus 1, sieve level z=sqrt(P)/(log P)^4, and doubled exclusions p=0,1 mod ℓ only at odd ℓ≤y=min(Y,P^ε) outside S. Here ε>0 is a fixed small absolute constant. All remaining primes ≤z forbid p=0 only. The proof of (7) loses O(1)+Σ_(ℓ≤y)log ℓ/(ℓ−1)≤log y+O(1) from log z, by the first Mertens estimate and convergence of Σ log ℓ/ℓ². Thus for sufficiently small fixed ε the main denominator is ≫log P times ∏_(3≤ℓ≤y,ℓ∉S)(ℓ−1)/(ℓ−2). The remainder z² log²(2z) is negligible in (3). This uses the quantitative proof, not a prime asymptotic at a fixed power sieve range.

The reciprocal of this product is ≪A(S)/log y. Indeed the full odd-prime product is bounded by the Mertens product times an absolute constant, and restoring S multiplies it by ≤A(S)∏_(odd primes ℓ)(1−1/(ℓ−1)²)^(-1), a convergent constant. Since P≥Y/2, log y≫log Y for large Y. This proves (3) uniformly over arbitrary S, including S taken from the particular terminal being bounded. Dividing by P and summing dyads up to Z≥Y gives

    Σ_(Y<p≤Z, p−1 avoids all forbidden ℓ) 1/(p−1)
       ≪ A(S) log(2+log Z)/log Y.                                         (4)

If Z<Y the sum is empty. The only non-elementary dependency for these bounds is the two-residue sieve argument already provided in the named W28 paper; its diagonalization and Mertens details are given there.

## The Euler product and the actual mass

Take S to consist of precisely the odd primes ≤Y dividing φ(m). For an ordinary odd p|m write p−1=2^i v with i≥1 and odd v>1. Among those with v generated entirely by S, sum their logarithmic loss log(p/(p−1))≤1/(p−1) using all integers 1+2^i v as an upper bound, with each pair (i,v) occurring at most once. The actual v divides d_Y by multiplicativity of φ on this squarefree label. The bound is

    (Σ_(i≥1)2^(−i)) Σ_(v|d_Y, v>1)1/v = σ_(−1)(d_Y)−1.

All other ordinary factors have p>Y and avoid p=1 modulo each odd ℓ≤Y outside S, because ℓ|p−1 would imply ℓ|φ(m). Use (4) up to Z=L⁴. Above Z the reciprocal loss from actual prime divisors is O(log m/Z)=O(L^(−2)). Since log(2+log Z)/log Y=(1+o(1))/C at fixed C, summing these three bounds gives (1).

On an ordinary time dyad H≤T<2H, eligible m have all primes ≤2H. Under normalized squarefree reciprocal weights on that set of primes, let W=log m/log(2H). The total unnormalized weight is O(log H). For every fixed λ>0 the expectation E exp(λW) is uniformly bounded: its logarithm is ≤Σ_(p≤2H)[exp(λ log p/log(2H))−1]/p=O_λ(1), by convexity and the first Mertens estimate. If log m>(log T)² then W≥0.9 log H for large H. For fixed j, W^j on this range is ≤O_j(H^(−5)) exp(8W). Multiplication by O(H/log²H) shows the total V_j of discarded labels on this dyad is O_j(H^(−3)), summable. All eligible labels with bounded starting time are finite in number. Finally, on large positive labels R_m=x+1/T, so in (2) the true log(R_F/R_m) is ≥δ−o(1). Take K/C smaller than δ/[4ζ(2)(1+δ/2)] to contradict (1) on every remaining late label.

## A uniform Brun tail that needs no height or rank cutoff

Independently of x, eligibility and T, every squarefree m and Y≥3 satisfy

    log(R_F/R_m) ≤ σ_(−1)(d_Y)−1 + O(σ_(−1)(d)/log Y).                     (5)

More precisely put H_i=2^iY, D(H)=σ_(−1)(d_H) and b_i=Σ_(ℓ|d,H_i<ℓ≤2H_i)1/ℓ over odd prime divisors. The large-prime remainder on the right may be replaced by

    O( Σ_(i≥0) D(2H_i) min(b_i,1/log² H_i) ).                              (6)

Only shells actually containing a divisor of d contribute. This gives a fixed finite cutoff, as opposed to a cutoff that grows with terminal time, for every family with bounded σ_(−1)(d). For example a fixed δ>0, a bound M on σ_(−1)(d), and log(R_F/x)≥δ force σ_(−1)(d_Y)≥1+δ/2 at all sufficiently late labels for some fixed Y=exp(O(1+M/δ)). Conversely, if d has no odd prime divisor ≤Y at such a label, σ_(−1)(d)≫δ log Y. These conclusions allow unrestricted magnitudes, ranks and multiplicities of all the unprescribed factors.

The local form (6) also permits total σ_(−1)(d) to diverge along the family. For example, if uniformly at all H≥H₀>e^e one has σ_(−1)(d_H)≤C log H/(log log H)^(1+ε), the tail after Y≥H₀ has size O_(C,ε)((log log Y)^(−ε)). This follows by summing 1/[log H_i (log log H_i)^(1+ε)] over the geometrically spaced H_i. Thus this much growth of the allowed small-divisor profile still permits a fixed finite cutoff for (2).

To prove (5)–(6), use the elementary two-linear-form upper sieve. Uniformly in every positive even integer a, the number of primes ℓ in H<ℓ≤2H for which aℓ+1 is also prime satisfies

    #ℓ ≪ (a/φ(a)) H/log² H.                                                 (7)

There is no size restriction on a. For the sieve on ℓ forbid the classes 0 and −1/a modulo each odd prime not dividing a, and just 0 at primes dividing a. It is enough, in the proof of (3), to use the two-class condition at the odd primes ≤H^ε and the one-class condition elsewhere, translating the second forbidden residue independently at each prime. The Chinese remainder count and Selberg diagonalization depend only on the number of classes. The local product is ≪(a/φ(a))/log H exactly as in (3), and the loss of log z in the lower bound for its sieve denominator is ≤ε log H+O(1). Both primes are larger than the sieve level for large H. Thus (7) holds even if a is very large. Small H are absorbed. In particular the sum of 1/ℓ in this dyad is O((a/φ(a))/log² H).

For each p with odd(p−1) not dividing d_Y, choose its largest odd prime factor ℓ>Y and write p−1=2^j uℓ with j≥1. Here u divides d and its prime factors are ≤ℓ, including the possibility of repeated ℓ. At H_i<ℓ≤2H_i we may use every u|d_(2H_i). At fixed j,u the reciprocal sum in ℓ is at most both b_i and the bound from (7) with a=2^j u. Multiplying by 1/(2^j u), summing j, and using positivity gives (6). The Euler-factor estimate needed here is

    Σ_(u|n) [u/φ(u)]/u ≪ σ_(−1)(n).

Indeed the local normalized ratio is at most 1+1/[ℓ(ℓ−1)] for unrestricted exponents, and the finite-exponent ratio is no larger: it is the mean of 1 on exponent zero and ℓ/(ℓ−1) on positive exponents under the weights ℓ^(−j). Their product is absolutely bounded. The extra factor 2 in (2^j u)/φ(2^j u) is harmless. Summing the second member of the minimum with D(2H_i)≤σ_(−1)(d) yields (5). The small-odd-part portion was already bounded by σ_(−1)(d_Y)−1. This proof acts directly on the prime factors of the actual integer m.
