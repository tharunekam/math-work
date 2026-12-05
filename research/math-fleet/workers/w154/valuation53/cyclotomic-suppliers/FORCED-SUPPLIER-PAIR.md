# Two forced primes in an uncharged repeated prime-power part

Let 53 be the unique repeated odd prime in a unitary perfect integer. Write its binary valuation as 2m with m odd. For any prime q≥11 and j≥2 with qʲ dividing m, set s=q^(j−1) and X=4ˢ. In the supplier partition of the binary seed, suppose the part for d=qʲ has zero 53-adic charge. Then **2X−1 and 4X−3 are both ordinary prime divisors in this part, and 4X−3 supplies 2X−1**. Neither is a binary root, so the part has at least three vertices.

## Forcing the parent

The least terminal is r=2X−1 by the exact product argument in [MERSENNE-TERMINAL.md](MERSENNE-TERMINAL.md). Every ordinary prime in this part is 1 modulo 3. Indeed, 5 already supplies the single factor 3, so another ordinary prime congruent to 2 modulo 3 would supply a second factor. The primes 3 and 5 are both in the separate part at d=1.

Choose one ordinary child for each nonterminal. Uniqueness of its supplier makes each child occur on one path. A parent p of t has p+1=kt with even k, and reduction modulo 3 gives k≡2 modulo 3. Thus k=2 or k≥8.

Consider the chosen path ending at r. If r has no predecessor on it, its contribution to the sum of 1/(p+1) is 1/(2X). If its immediate predecessor h has multiplier at least 8 then h≥8r−1. The contribution of h and its predecessors is strictly less than 2/(h−1), since every further predecessor g of t satisfies g−1≥2(t−1). The entire path in either case contributes at most 1/(2X)+1/(8X−5).

The other paths end at Mersenne primes t whose distinct odd exponents exceed u=2s+1. In increasing order, the ith such exponent is at least u+2i for i≥1. The remaining paths therefore contribute at most

    Σ_(i≥1) 2/[4ⁱ(r−1)] = 1/[3(X−1)].

But the actual product gap, bounded above by the sum over all paths, exceeds 63/[64(X+1)]. For X≥128 this is strictly greater than

    1/(2X) + 1/(8X−5) + 1/[3(X−1)].

After multiplication by 192X(X−1)(X+1)(8X−5) the difference is 40X³−2169X²+2225X−480. Substituting X=z+128 gives 40z³+13191z²+1413041z+48633504, positive for z≥0. Here X≥4¹¹. Consequently the immediate predecessor exists and its multiplier equals 2. This proves that h=4X−3 is prime and supplies r.

A root divides X^q+1. The first prime r cannot be a root since it is already supplied by h. If h were a root, the congruence 4X≡3 modulo h would give h dividing 4^q+3^q. Since s≥q, h≥4^(q+1)−3>4^q+3^q. Therefore h has a further ordinary parent.

## A restriction if the part has only one terminal

With one terminal the chosen paths form a single chain. Every vertex except the chain head is already supplied by its chosen predecessor. The head is the greatest prime in the part and cannot be supplied by another vertex. Thus the head is the sole binary root, its value is C=(X^q+1)/(X+1), and every nonterminal has exactly one ordinary child. Each such step replaces a prime p by the odd part of p+1.

Since C−1=X(X^(q−1)−1)/(X+1), its 2-adic valuation is 2s. The first four vertices from the head equal p_i=1+(C−1)/2^i for i=0,1,2,3. Indeed the previous vertices are 1 modulo 4, so p+1 has binary valuation exactly one. The chain cannot terminate in these steps: p_i>2X−1 for i≤3 since C≥X^(q−1)/2, X≥4¹¹ and q≥11. When q differs from 1 modulo 5, C≡q modulo 5 because X≡−1 modulo 5 and the alternating polynomial defining C has q terms. One of the four powers 2^i then equals 1−C modulo 5, forcing 5 to divide p_i>X. This is impossible. Hence **an uncharged repeated part with q≠1 modulo 5 contains at least two distinct Mersenne terminal primes**.

Also 4X−3≡0 modulo 11 whenever s≡3 modulo 5, as 4 has order 5 modulo 11 and 4⁴≡3. Thus every such s forces a positive 53-adic charge. These deductions hold for every positive 53-adic exponent. They are private mathematical results. The separate native Lean work covers the least-terminal inequality in the predecessor note.

## Excluding every repeated part in a verified exponent range

GIMPS reported independent verification for every Mersenne exponent below 84,267,107 on December 5, 2026, and lists the first 51 Mersenne primes there. Filter their exponents u for (u−1)/2=qᵏ with prime q≥11 and k≥1. Only u=107 survives, with q=53 and k=1. For this case 4^(s+1)−3=4⁵⁴−3 has proper divisor 11. Consequently every uncharged repeated part satisfies

    2s+1 ≥ 84,267,107,     s ≥ 42,133,553.

The larger prime divisor h=2^(2s+2)−3 exceeds 2^84,267,107. Also m is a multiple of qs, so the binary valuation a≥22s≥926,938,166. The run covers the independently verified GIMPS range, where the catalogue is exhaustive. The larger singly tested range is unnecessary. [GIMPS milestones](https://www.mersenne.org/report_milestones/) · [Indexed Mersenne primes](https://www.mersenne.org/primes/)

Run `python3 verify_gimps_filter.py gimps-exponents.json --live` to compare the 51 archived exponent values and verified cutoff to the primary sources. The same program without `--live` checks the prime-power factorization and the proper divisor using the frozen catalogue. The independent certificate table in this directory proves a shorter range directly without relying on the catalogue. The GMP generator and OpenSSL replay agreed on all 1,929 prime powers through 16,384 (1,650 proper divisors of the exponent, 204 of the parent, 39 of the terminal and 36 base-three Fermat witnesses for the terminal). Generate the larger table with `g++ -O3 -std=c++17 terminal_pair_certificates.cpp -lgmpxx -lgmp -o pair-check && ./pair-check 16384 > pair-certificates-16384.txt` and check `python3 replay_terminal_pair.py pair-certificates-16384.txt 16384`.

Whenever the largest odd prime of n is at most 2^84,267,107, or its binary valuation is below 926,938,166, every repeated prime-power part pays at least one unit of 53-adic charge. At most one first-power part is uncharged since each such part would contain 7 (including the case q=3), and 3² does not divide m. The sum of charges gives Ω(m)≤e+1 in either range.

In particular, for e=262144 and m=qᵇ with prime q≥11, there are at most five charged parts beyond the first. For b≥7 an uncharged repeated part must occur. More precisely, the ⌊(b−1)/2⌋ even exponents k=j−1≥2 always give positive charge, and each odd k with qᵏ<42,133,553 gives another one. This yields the following necessary lower bounds. They use only integer powers and the four allocation cases in [MERSENNE-TERMINAL.md](MERSENNE-TERMINAL.md).

| b | Lower bound on q | Reason |
|---|---:|---|
| 7 or 8 | 34 | At least one of q,q³,q⁵ must reach 42,133,553 |
| 9 or 10 | 348 | At least one of q,q³ must reach 42,133,553 |
| 11 or 12 | 42,133,553 | Already q must reach the cutoff |

The independent path refinement in [TWIN-MERSENNE.md](TWIN-MERSENNE.md) forces both Mersenne primes of exponents 2s+1 and 2s+3, together with their ordinary suppliers. It also forces q≡29 modulo 30 in every uncharged repeated part, so b≤6 for every other prime base.

These restrictions apply to a prime power, in addition to the global τ(m)≤13; in particular all cases with τ(m)=13 require a base reaching 42,133,553.
