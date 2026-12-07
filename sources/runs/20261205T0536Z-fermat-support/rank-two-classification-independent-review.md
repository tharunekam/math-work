# Complete classification when 4φ(m) has at most two distinct prime factors

**Theorem.** The positive integers satisfying 4φ(m)=3m+1 for which 4φ(m) has at most two distinct prime factors are exactly 1, 5, 85, 21845 and 1431655765.

## Excluding one odd prime

Set N=4φ(m). Suppose N=2^T q^b with an odd prime q and b>0. Then q≥5 because N≡1 modulo 3. The theorem in rank-two-fermat-divisor.md implies m≥2^16384+1. This bound uses nine explicitly verified proper Fermat-number divisors and a 21-pair rational calculation.

Let R=2^32. Among p|m with p−1 a pure power of two, 3 is excluded because φ(m)/m>3/4. Every other such p is a Fermat prime, while F₅=2^32+1 is composite. The infinite telescoping product over all Fermat numbers of indices ≥1 gives 3/4, so removing F₅ bounds the pure Euler contribution below by (3/4)(1+1/R). For each remaining p, write p−1=2^a q^e, e≥1. At most one parity of a is admissible for each e, by reduction modulo 3, giving total reciprocal mass at most 2/[3(q−1)]. If q≥R, the relative surplus above 3/4 is at least

    (1+1/R)(1−2/[3(R−1)])−1 = (R−5)/[3R(R−1)] > 1/(4R).

This exceeds the equation's exact relative surplus 1/(3m). Thus q<R independently of any prior two-base size bound.

For 5≤q<R let Fmin=2^128+1. Since m≥2^16384+1, we have m≥ceil((8qFmin−1)/3). Every p|m has p−1=2^a q^e. In the finite Euler-factor bound in unknown-fermat-rank-two-certificate.py, take r=q. There are zero factors involving a third prime. The positive numerical allowance for those factors is therefore a valid upper bound. The lower bound on m supplies the same target interval. Hence the script's zero survivors for 5≤q≤2^20 exclude all such q.

For 2^20≤q<R, put D₀=5·17·257·65537=(R−1)/3 and ρ₀=φ(D₀)/D₀=(3/4)/(1−1/R). Outside these four primes the total reciprocal mass is at most 1/(q−1)+2^(−127)<2^(−19). Here 2^(−127) bounds the unknown pure Fermat factors beyond indices 5 and 6, which are composite. If one of the four were missing, the Euler product would be at least ρ₀(1+2^(−16))(1−2^(−19))>3/4+1/(4Fmin), contradicting m≥Fmin. Thus D₀|m.

For completeness set w=1−[φ(m)/m]/ρ₀=1/R−(1−1/R)/(3m). Let B sum 2^(−a) over the actual p|m of the shape p=2^a q+1. Each such a is even if q≡1 (mod 3) and odd if q≡2 (mod 3). Write U₁ for their reciprocal sum, and U for the total reciprocal sum outside D₀. Then

* 0≤B−qU₁≤1/(3q), by the sum of 4^(−a).
* U−U₁≤1/[q(q−1)]+2^(−127), accounting for e≥2 and pure Fermat factors.
* U≤1/(q−1)+2^(−127)<2/q, and 0≤U−w≤U²/2 by the first two Bonferroni inequalities.
* 0<q/R−qw<q/(3m)<1/Fmin by the lower bound on m.

Summing these errors gives |B−q/R|<4/q throughout this interval. For j=floor(log₂ q), truncation to a≤j adds at most 2^(−j). This puts q within 5·2^(32−j) of a subset sum of the centers 2^(32−a) from the permitted parity. The union covers exactly the necessary dyadic blocks j=20,…,31. The independently rerun unknown-fermat-digit-cover.py gives zero survivors among every possible prime in that cover. This excludes every q when b>0.

## The pure power of two

If N=2^T, then 3|N−1 implies T is even. Write e=v₂(T)≥1. Every prime divisor p of m is then p=2^a+1 for a a power of two and a≥2. Since 2^a≡−1 (mod p), and 2a is a power of two, the order of 2 modulo p is exactly 2a. As p|2^T−1 we obtain 2a|T, hence a∈{2,4,…,2^(e−1)}. The squarefreeness of m follows from gcd(m,φ(m))=1. Therefore

    T = 2 + Σ_{p|m} a ≤ 2 + (2^e−2) = 2^e.

Since 2^e divides the positive integer T, equality holds and every permitted a occurs. The composite Fermat number 2^32+1 rules out e≥6. For e=1,…,5 the numbers 5,17,257,65537 needed by these prefixes are prime. The resulting m=(2^(2^e)−1)/3 are the five integers in the theorem; their products immediately give 4φ(m)=3m+1.

## Independent audit of the reusable interval computations

I checked exact script contents with Git blob identities bb3a4ff39bf61fe55cd03894a9ef894fd6d40cca (low bases and interval engine) and c21255918fcce7786f3c437b280aed88bd5749e7 (high-base cover). I also checked the three-prime derivation in unknown-fermat-digit-cover.md and its final transfer section at 7736575cb9f7f1a0635f14554159750d18a63821. The latter's use of q≤2^36 and 8qFmin<2^168 is valid; the direct q<R argument above is a shorter rank-two specialization. Its additional total reciprocal mass r/[(r−1)(Fmin−1)] accounts for all positive third-prime exponents; all signs used above still apply with that allowance. The source files for the Fermat-divisor lower bound have Git blob identities 4aafc750fefe235281106bf8d8dcd0eb6869bc5c (proof) and b9ddd735b664f0af056e209979cbd770ddbc0c40 (certificate).

The finite box tail is the sum of two infinite-strip upper bounds. All reciprocal additions are rounded up. Both interval-pruning tests compare exact integers. The minimum m in the code equals ceil((8rFmin−1)/3), including both possible residue classes of the numerator. In the coarse pass genuine primes are retained by the small-divisor tests. The fine pass adds only certified compositeness witnesses. The pure exponent restriction is safe because an odd factor of a would factor 2^a+1. Branches cover both choices for every retained candidate.

I reran both scripts with default arguments. The low pass checked 82,023 primes, with 73 fine passes and zero survivors. Its two node counts were 935,863 and 1,133. The high pass covered 491,518 residue-class integers; 84,193 passed the compositeness screen, of which 1,315 needed the fine pass. All were excluded. As an independent endpoint check, I generated every digit mask without pruning on its center until the end, intersected all closed intervals with each full dyadic block, and compared the resulting sets with the code's optimized unions for both parities. All 24 unions agreed exactly. The parity-filtered counts were 40,960 per block for j=20,…,30 and 40,958 for j=31.
