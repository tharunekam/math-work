# Two-block sparse masks and divisor-overlap energy

Research-only, generation 14. The exact balanced root is still open.

## Actual weighted overlap bound

Let A,B be disjoint finite Gaussian masks and partition the ordered cross pairs into blocks indexed by i. In block i assume differences are in (g_i), where d_i=N(g_i) is a positive product of split rational primes, and each vector occurs at most R_i times. Choose any collection of these blocks, with total actual ordered-pair mass P. Let X>=1 bound squared norms, let K be the cardinality of the COMPLETE actual cross-distance palette, and put L_ij=lcm(d_i,d_j). R_i is a vector-representation cap, not a scalar norm-representation cap.

For positive integer s the selected ordered pairs at squared norm s have multiplicity m(s) bounded by
    m(s) <= sum_i R_i 1_{d_i|s} r2(s/d_i).
This follows by dividing vectors by g_i, an injection onto Gaussian integers of norm s/d_i. The support of m is contained in the actual palette. Consequently P^2 <= K sum_{s<=X} m(s)^2, by Cauchy-Schwarz on actual support. In particular, if M bounds r2(t) for 1<=t<=X/min_i d_i, then
    P^2 <= K M^2 sum_{i,j} R_i R_j floor(X/L_ij).                 (1)
This is a weighted refinement of the previous factor-H bound. It accounts for intersections of norm divisibility conditions between different tag pairs, even when the tag alphabet grows. The floor sum is an upper bound on an energy, NOT a count of actual distances.

There is also a refinement without any pointwise divisor bound. For split-prime-supported a, the sum-of-two-squares formula gives r2(a t) <= tau(a) r2(t) for every t>=1: if an inert prime occurs to odd exponent both sides vanish; otherwise at split primes, (v_p(a)+v_p(t)+1) <= (v_p(a)+1)(v_p(t)+1). Powers of 2 do not affect r2. Thus, using s=L_ij t in each cross term,
    sum_{s<=X: d_i|s,d_j|s} r2(s/d_i)r2(s/d_j)
    <= tau(L_ij/d_i) tau(L_ij/d_j) sum_{t<=X/L_ij} r2(t)^2.
By the elementary second-moment estimate in generation 12, the last sum is at most C Y log(2Y) for Y=floor(X/L_ij)>=1, and is zero for Y=0. Hence
    P^2 <= C K sum_{i,j: L_ij<=X} R_i R_j
       tau(L_ij/d_i) tau(L_ij/d_j) floor(X/L_ij) log(2 floor(X/L_ij)).  (2)
No full CRT period is needed. For squarefree d_i,d_j, the product of tau factors is 2 to the number of prime factors of their symmetric difference. Repeated equal divisors may be grouped by adding their R_i. This gives a necessary constraint on multiscale masks, not a positive construction or an unconditional bound for arbitrary real sets.

## New actual balanced experiment

Choose two separate blocks of three split primes and take all 9 tags containing two primes from each block. For each tag choose the same number q of shortest Gaussian coefficients of even norm on the left and odd norm on the right, with all coefficient norms coprime to all six primes. Ties ordered lexicographically, coefficients restricted to [-20,20]^2. Multiply by the oriented Gaussian prime product for that tag. Coprime coefficients ensure distinct tags cannot share a point: the set of rational alphabet primes dividing its norm is exactly the tag. Opposite parity ensures disjoint colors. The common tag intersection contains at least one prime from each of the two blocks; each mixed cross pair therefore satisfies a genuinely pair-dependent norm divisibility constraint. No periodic replication or CRT fitting is used.

Three explicit prime alphabets and six quotas yield 18 complete cross spectra, tested with direct integer vector norms and separately expressed BigInt dot-product expansion. Exact vector multiplicities within each block are counted and used for R_i; every mixed-pair divisor checked. The results contain coordinates, block caps and all actual palette cardinalities, plus E=sum R_i R_j floor(X/L_ij) and its weighted variant before the logarithm in (2). The energy upper envelopes are kept separate from actual palette counts. The masks are primitive (gcd one) and do not produce a balanced asymptotic improvement.

## Review and limits

Cauchy-Schwarz is applied only to selected actual-pair multiplicities, so the complete palette is a valid upper bound on support. Cross terms in the finite square expansion have nonnegative summands; extending to all positive s<=X is valid. The quotient by a Gaussian generator preserves norm up to factor d_i exactly. Formula (2) uses split-prime support, so it cannot be used with arbitrary inert-prime generators without adjustment. The constant is absolute from the earlier second-moment proof. Actual R_i used for the experiment are exact finite maxima, not asymptotic packing estimates. The finite tests need not have polynomial height as alphabets grow, and cannot prove the root. Arithmetic reproduction is independent in expression and integer type, not independent human review.
