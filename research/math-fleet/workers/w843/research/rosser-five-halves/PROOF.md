# An alternating sieve with a five-halves Jacobsthal exponent

The proposed estimate is ∃ C, ∀ x ≥ 2, Y(x)^2 ≤ C*x^5. Its numerical first-discard bounds have been independently replayed. Twelve Lean modules give the ordered-prefix, error-sign, retained-divisor, shell-mass and rounding lemmas. Their native kernel check and the integration of the full dynamic program with the CRT interval estimate are pending. This result does not settle the nearly linear Erdős 687 conjecture.

## The large primes

Use fine_offset_grid and fine_grid_scale with b=128*c*2^m and B=2^(512b). They give x≤B and B^1024≤(2x)^1025 for x.log2+1≥2^40, with 1024≤c≤2048 and m≥14. Divide primes above 2^(3b) into bands 3≤j≤511, with 2^(jb)<p≤min(x,2^((j+1)b)), charged j+1.

Apply fifth_shell_from_ratio to the entire band. The ratio of the endpoint logarithms is (j+1)/j and log(1+1/j)≤1/j. The original Abel remainder is 2/(jb), which is at most 1/(1250j) for b≥2500. Thus S_j=139/(125j) is an upper bound on the reciprocal sum. Intersecting with the true endpoint x only decreases the sum. PrimeBands.lean implements this argument, which works for every j≥1.

Process primes in decreasing numerical order, also within a band. At the first selected prefix of the designated parity whose total charge a and final charge c satisfy 5a+12c>5*1229, omit that entire branch. Use even selected length for the lower polynomial and odd selected length for the upper polynomial. Each first omitted prefix contributes its weight times the full product over the remaining primes, with a single sign. The identity and the precise suffix are in FirstDiscard.lean and DiscardedPrefixes.lean. The same inequality holds pointwise at arbitrary weights in [0,1], including the actual divisibility indicators.

Every retained divisor has total charge ≤1229. At the stop parity, passing the gate gives 5a+12c≤5*1229. Therefore a subsequent charge no greater than c keeps the cost bounded. In the other parity, the next prefix is tested by the gate. The empty and singleton cases have charge at most 512.

On the independent product model v(p)=1/p, divide each omitted contribution by the density q_high. The exact product after its last prime cancels. For a partial band through the last prime, the inverse remaining denominator is bounded by that for the whole band, because all factors are positive and at most one. The denominator factors in the bands considered so far are therefore at least ∏_{i≥j}(1−S_i). The sum of products from k distinct primes in band j is at most S_j^k/k!, by expanding the kth power. The gate and parity depend only on the ordered charges. This gives the following finite upper recurrence.

Scan j from 511 down to 3. Store the sum of active prefix weights for each pair (charge, parity). Include the choice of no primes from the next band. For k≥1 multiply the previous coefficient successively by S_j/k. At the first cut add the coefficient times ∏_{i≥j}(1−S_i)^(-1) to the appropriate error, then stop this branch. Retain all terms before the cut. Round every division upward to a multiple of 2^(-96), including intermediate steps.

With Q=2^96, the upper numerators of the relative boundary errors are L=70951960017621237661976225377 and U=58937161321635811336625438456. Across 9,900,783 transitions the two runs reached 419,838 and 378,519 first-discard states respectively. Dense arrays and independently implemented sparse maps reproduced both numerators and every recorded intermediate total. Exact direct tests compared all 512 zero-one assignments for three budgets and both parities, as well as six positive rational inputs. The mixed density margin satisfies 32(Q−L)−(Q+U)=126673156056679048879997809896 > Q.

## The smaller primes and the interval

Set y=2^(3b). Sieve all primes through 2^(384c) exactly. This bottom wheel has a fixed bound independent of x. In the remaining m dyadic shells below y, take even Bonferroni orders r_j=4+2 floor(j/2), with j=0 outermost. The individual upper weight has mean U_j≥q_j≥1/5 by the dyadic bound S≤4/5. The total relative lower-bound deficit is at most 2*5*(4/5)^5/5! divided by 1−(4/5)^2/(6*7), below 1/32. The geometric sum of r_j*2^(−j) is 28/3. Each correction adds at most one y factor. Thus, up to the fixed wheel, the low modulus is at most y^(31/3)=2^(31b).

Let U_low, L_low be the smaller-prime upper and lower polynomials. A valid mixed lower polynomial is L_high*U_low−U_high*(U_low−L_low). For physical indicators a and b of the two surviving events, use l≤a≤u, low≤b≤high, and a,high≥0. The product-model mean factors across the disjoint prime families. It is at least q_high*U_low*((1−L/Q)−(1+U/Q)/32)≥q_all/32. Every divisor in the mixed polynomial has modulus ≤K*2^(1260b). Its coefficient has absolute value ≤2, by unique factorization into high and low parts, distinct selected subsets and the disjoint correction families of overfull low blocks. Each divisor has at most one unit of CRT error in an interval of H integers, so the full error is at most 2K*2^(1260b).

The established dyadic Euler-product argument gives q_all^32*x≥1 for sufficiently large x. The exponent of the error divided by q_all is therefore at most 1260*1025/524288+1/32=1307884/524288 < 5/2. Take H large enough that H*q_all/32 exceeds the CRT error, enlarging the universal constant for finitely many smaller x. This yields the proposed uniform bound on Y.

## Reproduction

Run `python3 -I reproduce.py recurrence.json`. This standard-library implementation recomputes both sparse integer recurrences, compares all intermediate totals, and performs all direct finite checks. `node exact-recurrence.mjs` independently emits the dense recurrence. IntegerRecurrence.lean implements a third independent recurrence and six small closed kernel checks. Its two full-size results still need a chunked kernel replay. The published numeric bounds, the generic Lean checks and the full Jacobsthal theorem have distinct verification statuses.

LowShellBudget.lean gives an exact finite telescoping identity for the shell charges rather than passing to an infinite series. The generator generate_kernel.py emits 256 independent four-band transition checks, two complete parity chains and all 256 boundary arrays. A full kernel acceptance requires every one of those checks and the two assembled chains.

OrderedSupports.lean shows that distinct input-prime lists give unique finite-set representatives for the retained terms. Its proof uses the pinned List.sublist_cons_iff and the five-argument disjointness clause in List.nodup_append.
