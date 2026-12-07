# Terminal squares and long trailing zero strings in A067599

For an integer n write E(n) for the ascending concatenation of each prime followed by its positive exponent. The preceding no-perfect-power checkpoint proved that any powerful fixed point is even, coprime to five and has largest-prime exponent two. The existence of a general fixed point remains open.

## Largest prime of a powerful fixed point

Let q be its largest prime. Write F for the product of all preceding full prime-power factors, C for their concatenation and D for the least power of ten greater than q. The equality is exactly Fq²=10DC+10q+2, whence (Fq−5)²=25+F(10DC+2). The prefix contains 2², and q is at least 41 by the earlier complete smooth-factor search. In particular Fq≥5. SquareTail.lean verifies this implication for arbitrary natural numbers satisfying the equation, and verifies the residues 4 and 0 modulo eight when q is 1 and 3 modulo four respectively. Since 4 divides D, the earlier prefix in each decimal expression is a multiple of 40.

For 41≤q≤97, the exact residue join in powerful_square_join.py enumerates 115585 small prefixes, 38398 possible suffixes and 7875 candidates satisfying the entire suffix-width congruence. None satisfies the full equality. This covers all 14 prime choices in the range. For q≥1000000 use even_square_frontier.py up to the existing rigorous global bound 27309594. The search splits q by decimal width, applies the same product-of-width and ordered small-prefix bounds as the earlier powerful-number proofs, and tests the displayed discriminant for each permitted prefix and suffix. Every remaining tail factor p≥37 has penalty p²/(10D(p))>1, multiplied by p^(e−2)·10/D(e) at higher exponents. The combined penalty is strictly less than the stored bound. For each decimal-width interval the terminal factor requires a prefix gain strictly exceeding q²/(10D), with q strictly larger than all chosen tail primes. Using its minimum over the interval deliberately retains extra candidates. All 148747 discriminants were tested with exact integer square roots and none was square. These two searches, combined with the earlier 37-smooth exclusion, restrict the largest prime of any powerful fixed point to 101≤q<1000000.

## Singleton prime factors forced by trailing zeroes

Write j≥2 for the number of terminal zero positions under consideration: 10^j divides n. Let e0=10^j and let s be the number of prime factors of n having exponent exactly one. Let p be the largest prime. Its exponent is at least e0 since its decimal block must itself have at least j terminal zeroes. Primes 2 and 5 each occur at least twice. For s≥139 the largest prime is distinct from both. The previous width budget is G=10^27/402245102011858274169 < 10^7. Removing the contribution of the largest prime's excess exponent gives p^(e0−2)<G·100^s·e0. This inequality holds without the powerful assumption.

Each individual singleton r contributes at most min(r,10D(r)/r) to the earlier repeated-factor gain. Indeed its unrestricted width gain is 10D(r)/r and G already includes max(1,10D(r)/r²). The quotient is the stated minimum. Given s, the previous inequality gives an exact integer maximum possible largest prime. The (s+3)rd prime is a lower bound because 2, 5 and the terminal prime all repeat. In each short interval for p, terminal_singleton_distinct.py bounds the gain by taking the s largest ceilings of the possible singleton contributions among all primes below the interval's upper endpoint, except 2 and 5. This enlarges the set of admissible contributions. Comparing against the lower interval endpoint excludes the entire interval when its bound fails.

The two resulting lower bounds are 173 singleton primes and at least 740 decimal digits if 100 divides n, and 2600 singleton primes and at least 14446 decimal digits if 1000 divides n. For the size certificate multiply 10^j, the lower bound for p to the e0 power, and the s smallest primes other than 2 and 5. These are disjoint factors in the fixed point; using the first possible primes only decreases that product. The exact count-by-count interval receipts are stored with the programs.

The width inequality gives a uniform result for every j≥4. First s≥10^(j−1): otherwise G·100^s·e0<10^(7+2s+j)≤10^(j+5+e0/5), whereas p≥5 gives p^(e0−2)≥10^((e0−2)/2) and (e0−2)/2≥j+5+e0/5. As p≥s+1, p≥10^(j−1). Taking integer powers of ten on both sides now gives 2s>(j−1)e0−3j−5. For j≥4 the right side is at least 2e0, so p≥e0. Substituting this sharper bound gives

    2s > j·10^j − 3j − 7.

In particular, for 10000 dividing n there must be at least 19991 singleton prime factors. At most 10^(j−1) of these distinct primes can be smaller than 10^(j−1). Their product and the disjoint terminal factor independently give log10(n) ≥ j·e0+(j−1)(s−10^(j−1)), establishing liminf log10(n)/(j²·10^j) ≥ 1/2 along any fixed points with increasing trailing zero counts.

## Inverse periods

The unordered divisor search of 10^k−1 previously covered 1≤k≤40. The new exact results for 41≤k≤68 cover 2343190 denominators of exact order and 6559810 width pairs. None passes the necessary encoding test. The archived 397 recursive Lucas primality certificates verify every prime in every full factorization used. This applies irrespective of the original cofactor size.
