# Near-full sign-list sieve: total log height o(b^(3/2))

Research only; ordinary proof, not fully Lean verified. This supersedes the height range in GROWING-ORDER-SIEVE.md for the same concrete zigzag and fixed-seed alphabets. The improvement comes from discarding a prime whenever it loses even a 1/h fraction of the retained signs, instead of a fixed fraction. This avoids an exponential-in-h loss in the summed relation count.

## Statement

Under the private split-prime zigzag hypotheses of ORBIT-SIEVE-DENSE-MASKS.md (3<=q<=b^D fixed D), or the fixed Gaussian seed hypotheses of FIXED-SEED-SIEVE.md, assume

  log P = o(b^(3/2)).

Then log K=log V+o(b), where K is the actual complete scalar palette and V the exact attained oriented difference-vector count. For the two concrete alphabets (zigzag or the 36-point code-95/119/479 seed), every pair of fixed-positive-density submasks has K' >= n 2^(b/2-o(b)). The proof applies uniformly along sequences satisfying the stated little-o height condition. It does not exclude height comparable to or larger than b^(3/2).

## Proof

Put f=max(1,log P/(b log b))=o(sqrt(b)/log b), h=floor(sqrt(b)/log b), and Y=b^(h/4). Thus f/h=o(1), h^2=o(b), and h^2 log b=o(b). Use the two sampling laws of the orbit-sieve proof: uniform local differences or uniform local ordered pairs. Condition on the unordered sign orbit of each local difference. The nonzero orbits give independent fair signs. At least 3b/4 paired block products (or single Q_j for a fixed seed) are <=b^(4f). Discard blocks with an inadequate private product for a signed relation of length 2h: Q_j<=2hq for zigzag, or Q_j<=(2h diam(C))^2 for a fixed seed. For zigzag there are none if q>h, and O(h^2) otherwise, using disjointness of the private products; for a fixed seed also O(h^2). These losses are o(b). Since nonzero orbits have a fixed positive probability, Chernoff gives a retained sign list J with s=|J|>=c b except exp(-Omega(b)) probability, for a fixed c>0. Condition on the remaining signs if desired.

As in the orbit proof, each retained group's normalized nonzero Gaussian norm has logarithm O((f+1)log b). The total number of incidences of rational prime factors >sqrt(b) with these s norms is O(b(f+1)). **Now call a prime bad if at least s/h of the retained normalized norms vanish modulo it.** The number of bad primes is O(h(f+1)). For any other prime, each of the two split components has at least s(1-1/h) nonzero coefficients, apart from at most one own selected group. This stricter bad-prime criterion is affordable at the present height.

Selected primes: for p>sqrt(b) not bad, the Fourier atom bound is O(1/sqrt(b)+1/p)=O(1/sqrt(b)). There are at most 2b f selected primes >sqrt(b), not merely O(b f log b): their product divides P and each has logarithm > (log b)/2. After dividing out the forced private gamma_j for an absent digit, the same split-component argument applies as before. Thus expected extra selected factors above sqrt(b) outside the bad set number O(sqrt(b) f). Add <=sqrt(b) small primes and O(h(f+1)) bad primes.

For unselected split primes sqrt(b)<ell<=Y outside the bad set, take t>=s(1-1/h) nonzero retained coefficients and Halasz parameter M=t/(100h). The finite-field theorem with absolute constant C (Ferber–Luh–McKinley, arXiv:1910.03619v1 Theorem 2.1) bounds the atom by

  1/ell + C R_h/(2^(2h)t^(2h)sqrt(M)) + exp(-M).

The sum of the first term over the components is O(log Y)=O(sqrt(b)); the last contributes O(Y exp(-Omega(b/h)))=o(1), since h^2 log b=o(b). We may count all ordered signed 2h-tuples of the s retained groups, including those whose coefficient vanishes at the prime. Their count is <=(2s)^(2h). For a nontrivial tuple, private-prime reduction ensures its cleared Gaussian relation is nonzero, exactly as in the growing-order proof. Its reduced norm has logarithm O(h(f+1)log b), so it contributes at O(h(f+1)) primes >sqrt(b), and at most twice that many components. Sum across all tuples and divide by the Halasz denominator, bounded below using t>=s(1-1/h). Now

  (s/t)^(2h) <= (1-1/h)^(-2h) = O(1).

Consequently the nontrivial part of the summed atom bound is O(h^(3/2)(f+1)/sqrt(b)), with no exponential-in-h factor.

For trivial tuples, every index has the same number of plus and minus occurrences. Pair these occurrences. A uniform upper bound on the tuple count is (2h)!/h! * s^h <= (2h)^h s^h: choose a pairing of 2h labelled places, assign a common index to each pair, and choose which member of each pair is positive. The pairing need not be unique, so this is an upper bound, not an equality. With the same denominator and at most 2Y components, the trivial contribution is bounded by

  O(Y (h/(2s))^h sqrt(h/b)).

Since s>=c b, h<=sqrt(b)/log b and Y=b^(h/4), it tends to zero. The exceptional probability of too few eligible nonzero orbits, multiplied by Y+2bf+sqrt(b), also tends to zero.

In total the expected number of distinct split factors of the reduced norm that are either <=Y or selected at any size is at most

  E_b=O(sqrt(b)(f+1)+h(f+1)+h log b+h^(3/2)(f+1)/sqrt(b)+1)
     =o(b/log b).

This is a uniform conditional estimate on the good sign-list event plus the negligible exceptional contribution. Zero vectors can be given a separate bad flag and omitted. In particular the count is <=T_b=o(b/log b) outside o(1) mass for a deterministic choice of T_b; for example take the ceiling of sqrt(E_bound * b/log b) for any explicit upper-bound expression E_bound=o(b/log b) with E_bound>=1. Markov gives the claim.

For a fixed positive label L, at most T_b selected primes are extra, so its support uncertainty costs exp(o(b)), by the binomial bound of ORBIT-SIEVE-DENSE-MASKS.md. Fixing support fixes the reduced norm. Its log height is <=b f log b+O_D(log b), and each of the at most T_b small/selected split factors contributes O(log b) to log of its Gaussian representation count. Their total is o(b). The remaining split factors exceed Y; their total exponent is <=(b f log b+O_D(log b))/log Y=O(b f/h)=o(b). Thus the number of good attained vectors at each actual scalar label is exp(o(b)) uniformly.

For uniform differences the odd parity retains a fraction tending to 1/2; counting good odd vectors proves log K=log V+o(b). For uniform ordered pairs of the concrete alphabets the odd-transition count exceeds b/2-b^(3/4) with probability 1-o(1), and a specified vector then has <=2n 2^(-b/2+o(b)) ordered representations. Intersect good edges with arbitrary fixed-positive-density submasks exactly as in the original orbit argument. The number of good edges at any scalar label is at most 2n 2^(-b/2+o(b)), giving K' >= n 2^(b/2-o(b)). All counts are actual attained vectors and distances.

## Review and limitations

The crucial denominator is the actual retained sign-list size s, not b. Removing primes with at least s/h zero coefficients costs O(h(f+1)) primes by a count of prime-group incidences, whereas using a fixed fractional cutoff would lose an exp(O(h)) factor. Large selected primes number at most 2bf by the total log height, and the matching-pair bound controls trivial signed relations for h near sqrt(b)/log b. These changes are essential for the new o(b^(3/2)) range. The Halasz inequality is used at growing h with its stated absolute constant; its parameter conditions are both satisfied. The proof is ordinary mathematics with same-worker internal review, not an external review or full formalization. The result is a family-specific obstruction, not an unrestricted planar lower bound or root proof. At the remaining high-height regime one needs a new mechanism, because this proof's small-factor expectation and large-factor exponent bound cannot simultaneously be made o(b) by the given choice of h.
