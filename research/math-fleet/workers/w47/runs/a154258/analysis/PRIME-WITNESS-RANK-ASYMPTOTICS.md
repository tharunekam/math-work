# How often do the largest nearby primes represent the input?

Let k=k(X)≥1 count primes backward from the target, including a prime at the target. Write L=log(k log X) with natural logarithms and φ=(1+√5)/2. The number of inputs n≤X with at least one A154258 prime witness among the largest k odd primes at most n is asymptotic to

    (4/(9 log²φ)) (X/log X) L²,

uniformly along every integer sequence k for which L² log(2+L)=o(log X). Each target parity accounts for half this asymptotic. For four consecutive inputs n through n+3, require the *same* prime to represent all four and count its rank among odd primes at most n+3. Then the number of bases is asymptotic to

    (1/(3 log φ)) (X/log X) L

when L log(2+L)=o(log X). This time all but O(X/log X) successful bases are even. In particular the nearest-prime counts have constants 4/(9 log²φ) and 1/(3 log φ), multiplied by (X/log X)(log log X)² and (X/log X)log log X respectively. These statements count distinct inputs. For every k the corresponding upper bounds below also apply outside the asymptotic ranges.

### Distinct Fibonacci shifts

Let A(y) count the distinct admissible deficits through y. For a single target, the number of eligible index pairs equals (4/(9 log²φ))(log y)²+O(log y). Indeed the ordinary and squared index limits are log_φ y+O(1) and one half log_φ y+O(1). Imposing the individual caps y/2 gives an inner rectangle with the same main term. Eight of the nine pairs of index residues modulo three are eligible, and four yield each shift parity. Passing to distinct deficits costs only O(log y). At two different squared indices with maximum t≥7, equality has only the two exceptional index configurations per t in the exact near-collision lemma in ../shift-difference/DIFFERENCE-REDUCTION.md. The remaining unequal squared indices are bounded. Equality then bounds the difference of two distinct ordinary Fibonacci numbers and hence both ordinary indices. Within a single squared row the ordinary Fibonacci numbers are strictly increasing from index two.

For four inputs, the exact deficit set is 2,3,4 and the eligible odd Fibonacci squares with index at least four. Two out of three squared indices occur, giving A(y)=(log y)/(3 log φ)+O(1). For odd base n the prime must use one of the two even deficits 2 and 4. The shifts of opposite parity must hence supply the main term for even bases. See FOUR-CONSECUTIVE-TWIN-PRIMES.md.

More generally, for any fixed pattern with at least two offsets, the finite unions of rays in COMMON-PRIME-PROGRESSIONS.md give A(y)=c log y+O(1), or a finite exact set. A ray is retained with its actual eligible indices only. Distinct intercepts within either type have finitely many coincidences. An ordinary Fibonacci value and a squared value with fixed translations can coincide only finitely often, by the two Fibonacci neighbors bracketing F_t² whose distances tend to infinity. Thus c is computed by grouping equal intercepts and taking the union of index classes. For the logarithmic case the same one-dimensional rank asymptotic holds with this c.

### Counting by prime rank

Here is a general argument for either exponent r=1,2 and a fixed pattern of width B containing zero. Write C for its eligible deficit set. Suppose A(y)=c log^r(e+y)+O(log^(r−1)(e+y)) with c>0. List the P odd primes at most X+B in order. Cap successor prime positions by the common endpoint X+B+1, and let R_i be the distance from prime p_i to its kth successor, using that endpoint whenever needed. The gaps telescope with multiplicity at most k, so ΣR_i≤k(X+B+1). For any successful base from prime p_i its deficit is at most R_i, because p_i is among the last k primes at n+B. The increasing functions log(e+y) and log²(e+y) are concave for y≥0. Jensen gives the upper bound

    c P log^r(e+k(X+B+1)/P) + O(P log^(r−1)(e+k(X+B+1)/P)).

The prime number theorem gives P∼X/log X. This argument uses the full prime list, even when intervening primes do not represent any of the targets.

For the matching lower bound take Y=floor(k log X exp(−√L)), so log Y∼L in the displayed ranges, Y=X^o(1), and Y/(k log X) tends to zero. Discard primes beyond X−Y−B and those with at least k further primes in (p,p+Y+B]. The first exclusion is o(P). For the second, sum the prime-pair upper-bound sieve over differences d≤Y+B and divide by k. Its bound for nonzero even d is O(X/(log X)² times the product of 1+1/q over primes q dividing d), uniformly here. Odd differences between two odd primes are impossible. The average of the product is bounded, by expanding in squarefree divisors and summing their reciprocal squares. Hence the second exclusion is O(X(Y+B)/(k(log X)²))=o(P). For each retained prime every h∈C up to Y gives an actual base n=p+h in range, with p among the last k primes at the largest target n+B. This counts (1+o(1))P A(Y) pairs.

To count distinct bases subtract repeated bases. Distinct h,h′ have the prime pair difference h−h′. For any d≤Y, the sieve product is O(log log(3Y)). For primes dividing d up to log(3Y) this is Mertens' upper product bound. For larger prime divisors the sum of the reciprocals is O(1), by bounding their number by log₂(3Y). Consequently duplicated pairs cost O(A(Y)² log log(3Y) X/(log X)²). This is o(P A(Y)) exactly in the sufficient range stated above. The second Bonferroni inequality gives the desired lower bound. If C is finite and nonempty, the same argument with a fixed Y containing C yields asymptotic |C| X/log X already for k=1.

The prime-pair estimate used here is the standard uniform upper-bound sieve for two translates. See O. Ramaré, Topics in Multiplicative Number Theory, chapter 16 (https://ramare-olivier.github.io/TME-EMT/Latex/booklet.pdf), and the bound for π_h(x) in Y. Gao, AIMS Mathematics 11 (2026), 36517–36538 (https://doi.org/10.3934/math.20261412). The analytic argument is independent of any unproved distribution law for consecutive prime gaps.

For perspective, fixed k and even all k with log(k log X)=o(√log X) give density zero for one original input by the upper bound alone. For every nontrivial fixed pattern the upper bound gives density zero whenever k=X^o(1). This coexists with positive lower density of four-input bases with *some* common prime and with the exceptional large clusters in GROWING-PRIME-CLUSTERS.md. None of these asymptotics establishes pointwise existence. The exact small-X control in prime-rank-count.mjs enumerates all eligible witnesses and independently recovers the nearest-prime count by prime gaps.
