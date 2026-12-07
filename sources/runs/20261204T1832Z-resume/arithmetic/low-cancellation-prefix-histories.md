# Low-cancellation prefix histories at 3/4

Paper result for the existing w28 Erdős 50 investigation. Its input checkpoint is a1c16307c79e392853df203c6720cd88cac0fe3a, especially signed-defect-counting.md and small-defect-root-series.md. No differentiability hypothesis is needed below. No full Erdős 50 proof or formal receipt is asserted.

For squarefree m let r_m=φ(m)/m, k_m=4φ(m)−3m, L_m=4φ(m). At a positive defect put A_m=L_m/k_m=1+3m/k_m and W_m=1/(k_m log²(2A_m)). The necessary right-root series uses the additional eligibility condition P⁺(m)<A_m. We give an unconditional subseries bound even before imposing that eligibility condition.

## A permanent residue restriction

Any r_m>2/3 has gcd(m,6)=1, since the individual factors at 2 and 3 would be at most 2/3. Reduction modulo 3 gives k_m≡φ(m). If any p|m has p≡1 (mod 3), this residue is zero. Otherwise all p|m are 5 (mod 6), and φ(m)≡1 (mod 3). Thus every sufficiently near pattern on either side of 3/4 has k_m≡0 or 1 (mod 3), and k_m is odd. In particular there are zero nearby patterns of *either* sign with k_m≡2 (mod 3). For the signed counting model, the previously related squarefree, divisible-by-3 quotient-two Lehmer image at k=−1 is empty in the large-m regime. This exclusion does not decide the k=+1 equation.

If 3∤k_m and k_m>0, every increasing-prime ancestor of m, including 1, has positive defect and has defect 1 (mod 6). Every selected prime is 5 (mod 6). Hence a prefix with a selected prime 1 (mod 3) cannot subsequently enter defect one, no matter how large the rank or the other defects become. There is a further restricted class: when 9|k_m and gcd(m,6)=1, write k_m=3t. The identity 4φ(m)=3(m+t), with 3|t, gives v₃(φ(m))=1. Exactly one selected prime is 1 (mod 3), that prime has v₃(p−1)=1, and the remaining primes are 5 (mod 6).

More generally for x=a/b>2/3 with 3|a and gcd(a,b)=1, if r_m>2/3 and the nonzero k=bφ(m)−am satisfies v₃(k)≠v₃(a), then v₃(φ(m))=min(v₃(k),v₃(a)) by the nonarchimedean valuation of am+k. This bounds the total number of selected primes in 1 (mod 3) by that same integer. In the unit case every selected prime is 5 (mod 6) and k≡b (mod 3).

## A convergent subseries with re-entries and unbounded allowed predecessor defects

Write n₀=1, n_i=∏_{v=1}^i p_v for the increasing primes in the pattern, k_i=k_{n_i}. Fix C≥0 and
         
    0≤δ<½ log(4/3.99).

Take all endpoints n_l with k_l>0, 3∤k_l, for which every initial segment r=1,…,l satisfies

    ∑_{1≤i≤r, k_i>91} log k_i ≤ C+δr.                                (1)

Then the sum of W over these endpoints is finite, with constants allowed to depend on C and δ. In particular this bounds all entries and re-entries into defect one with (1), irrespective of rank. The special case in which every ancestor defect is at most 91 requires no bound on the number of excursions out of defect one. Condition (1) also allows individual earlier defects to grow without a fixed cutoff as the rank grows. The statement is about this single class at fixed C and δ. Pointwise membership for some endpoint-dependent constant C gives no summability conclusion.

**Weighted counting in the prime tree.** Work throughout the positive-defect tree of primes 5 (mod 6), so all defects j and k are 1 (mod 6). At a parent with L=4φ(n), a child formed by q has k=jq−L. In particular a prospective k determines at most one prime. Different child defects differ by at least 6j. Assign potentials

    v(1)=1,  v(7)=0.380,  v(13)=0.315,  v(j)=0.252 for j≥19.

Put a(k)=1 for k≤91 and a(k)=1/k² for k>91. At every noninitial parent we claim

    ∑_{children k} a(k)v(k) ≤ 3.99 v(j).                              (2)

For j=1 the sixteen candidates k=1,7,…,91 give candidate primes q=L+k in a progression of difference 6. At least three candidates are multiples of 5 and at least two are multiples of 7, with at most one overlapping in these sixteen positions. Every q here exceeds 7 because any noninitial parent has L≥16. Thus at most twelve survive. Their potential is bounded by 1+0.380+0.315+9(0.252)=3.963. For j=7 there are at most three candidates, with at most one in {1,7,13}, giving at most 1+2(0.252)=1.504. For j=13 there are at most two, again at most one in that small set, giving 1.252. For j≥19 there is at most one, giving 1. The additional contribution of all k>91, in *every* row, is at most 0.252∑_{k>91}k⁻²≤0.252/91. Each resulting bound is strictly smaller than 3.99 times its stated parent potential. The root n=1 has finite penalized offspring sum by one candidate per k. Thus, summing over all depth-l histories,

    ∑ v(k_l) ∏_{i=1}^l a(k_i) ≪ 3.99^l .

For (1), the product is at least exp(−2C−2δl) and every v is at least 0.252. The number of eligible histories at depth l is at most O_C((3.99 exp(2δ))^l). This counting bound uses only the endpoint version of (1).

**Growth of actual denominators.** Every prefix version of (1) gives log k_i≤log 91+C+δi. The predecessor identity k_i(p_{i+1}−1)=3n_i+k_{i+1} implies n_{i+1}≥3n_i²/k_i. Distinct increasing primes give n_i≥(i+1)!. Hence, uniformly for these histories, for any fixed c<2 and all sufficiently large i,

    log n_{i+1}≥ c log n_i,             log A_{n_i}≥½ log n_i.

The first inequality follows because the loss log k_i=O_{C,δ}(i) is o(log n_i); the second uses A=1+3n_i/k_i. Beginning at the uniform threshold, log(2A_{n_l})≫_{C,δ,c}c^l. Choose 1<c<2 with 3.99 exp(2δ)<c². Multiplying the depth count by 1/log²(2A_{n_l}) and summing the geometric series proves the assertion, since k_l≥1. Bounded depths have finitely many qualifying histories by (1) and child uniqueness. This proof charges the entire counted ancestry from n₀=1. It does not deduce global convergence from decay relative to an uncontrolled collection of entry weights.

## Real cyclic roots and crossings persist in the surviving residue class

The zero residue exclusion cannot be extended to a rank barrier even with the joint conditions of root eligibility, gcd(m,φ(m))=1, and all selected primes in the forced progression. For every Y>5 and even for every fixed modulus B≥1, use the primes q>Y in the progression −1 modulo M=lcm(6,B), starting past M if necessary. Process them in increasing order and retain q if no earlier retained p divides q−1. Every finite retained pattern m is squarefree and gcd(m,φ(m))=1, since for p<q the only possible cross-divisibility is p|q−1.

The retained primes have divergent reciprocal sum. Here are the details of the sieve step. For any prime p≥5 a prime q≡1 (mod p) is at least 2p+1. The Montgomery–Vaughan Brun–Titchmarsh bound and partial summation from 2p yield, with an absolute C₀ and X≥3,

    ∑_{q≤X prime, q≡1 (mod p)} 1/q
      ≤ C₀(1+log log(3X))/(p−1).                                     (3)

Indeed the endpoint is at most 2/((p−1)log 2), and the integral of 2/[t(p−1)log(t/p)] from 2p to X is at most the stated quantity. If the retained reciprocal sum were finite, its infinite product of (1−1/(p−1)) would be positive. For a finite initial set F of retained primes, the primes in the original progression that avoid 1 (mod p) for every p∈F have reciprocal sum

    (d_F+o_F(1)) log log X,     d_F=1/φ(M)∏_{p∈F}(1−1/(p−1)).

This follows by the Chinese remainder theorem and the fixed-progression Mertens theorem; the retained primes do not divide M. Every such prime after the finite starting cutoff is either retained or rejected by some retained p outside F. The d_F are bounded below by a fixed positive d. Choose F with C₀∑_{p retained, p∉F}1/(p−1)<d/2, sum (3), and divide by log log X. This contradicts the lower bound d. The argument requires no uniform asymptotic in the CRT modulus, since F is chosen before X tends to infinity.

Thus the Euler product over the retained sequence decreases to zero. No finite prefix equals 3/4 since all its denominators divide odd integers. Stop at the first strict passage, writing the pair as m and mq, with r_m>3/4>r_{mq}. Its parent has P⁺(m)<q<A_m and 0<r_m−3/4<r_m/q≤1/q. Its child has 0<3/4−r_{mq}≤(3/4)/q. Both have gcd equal to one and signed defects 1 (mod 3); all retained primes are 5 (mod 6). The crossing rank is greater than (Y−1)log(4/3), because every selected logarithmic increment is less than 1/(Y−1). Taking Y to infinity gives genuinely eligible right roots and actual left first crossings of unbounded rank, with arbitrarily large smallest prime and vanishing distance to 3/4.

These examples can even force *large* absolute defects on both sides. Choose B=2^v with v≥3, and Y sufficiently large that the parent already has rank at least v. Since all selected primes are −1 modulo 2^v, each prefix of rank s≥v has m≡(−1)^s and 4φ(m)≡0 (mod 2^v). Consequently k_m≡±3 (mod 2^v). Both signed integers ±3 are excluded by k_m≡1 (mod 3). Thus |k_m|≥2^v−3 for both crossing vertices. This construction provides neither defect-one entries nor a lower bound for the divergent sum of weights; it demonstrates that simultaneous residue filtering, actual root eligibility, and loss-free denominators cannot force bounded rank or bounded absolute defect.

Primary analytic inputs for this last construction only:
- H. L. Montgomery and R. C. Vaughan, The large sieve, Mathematika 20 (1973), 119–134, https://www.cambridge.org/core/journals/mathematika/article/abs/large-sieve/2B0269C6D6662EED351C6C06AA8D62ED (see canonical DOI https://doi.org/10.1112/S0025579300004708).
- K. S. Williams, Mertens' theorem for arithmetic progressions, J. Number Theory 6 (1974), 353–359, https://people.math.carleton.ca/~williams/papers/pdf/057.pdf.

Unresolved: actual defect-one entries with unrestricted historical defect cost, the full positive root series, and the two simultaneous first-crossing limits. The results above give no derivative conclusion at 3/4 or any other point.
