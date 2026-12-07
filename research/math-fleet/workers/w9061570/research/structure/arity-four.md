# The greatest prime at arity four

For every fixed point of A067599 with exactly four distinct prime factors, its greatest prime has exponent one. Together with the two- and three-prime classification and the prime-power exclusion, this shows that an even fixed point, or any fixed point with a repeated greatest prime, needs at least five distinct prime factors. These are ordinary finite proofs with executable exact-integer certificates. The registered existential theorem remains open.

Use D(x) = 10 raised to the decimal digit count of x. Let the factors be p^a,r^e,s^f,q^b in increasing order. The code is strictly less than the first block plus one times all later decimal widths. The leading ratio (pD(a)+a+1)/p^a is at most 11 and each later block width divided by its corresponding prime power is at most 100. As in the two- and three-prime proof, each exponent j then satisfies 2^(j−1)/j < 11,000,000. In particular j≤29, and the programs allow the conservative bound 31.

## Terminal exponents at least three

The initial bounds give q^b < 110000 D(q)D(b). If 3≤b≤9 then q²<11,000,000, since D(q)≤10q and D(b)=10. For 10≤b≤31 the stronger q^9<110,000,000 follows. In either case q<4000. Even b forces p=2; odd b forces p≥3.

The forward program fixes the last three sites. Set P=r^e s^f q^b, W=D(r)D(e)D(s)D(f)D(q)D(b), and let T denote the integer literal for the last three blocks. The actual identity is Pp^a−WD(a)p=aW+T. For a=1 solve it linearly. For a≥2, the predicate that its left side is at least the positive right side is monotone for integer p≥2: before Pp^(a−1)−WD(a) becomes positive the inequality is false, and after it becomes positive both factors increase. All preliminary cuts use the strict width bounds. In particular (pD(a)+a+1)/p^a decreases with p for a≥1, so the smallest eligible prime yields a valid upper bound. This run found no integer first root. The independent reverse program instead fixes p,r,q and uses digit intervals to solve for s, with s^f as the only nonlinear term. Its 2,814,568 linear tests and 5,295 nonlinear brackets also found zero integer roots.

## Terminal exponent two

Here N ends in an odd-prime digit followed by 2. It is divisible by four and coprime to five. Thus the leading prime is 2 with a≥2 and the three odd primes all differ from 5. Moreover, for L digits in q, the defining equation implies
min(a,L+1)=min(v₂(10q+2),L+1).
This follows directly by reducing N=(10q+2)+10^(L+1)C modulo 2^(L+1), since the earlier code is C. The leading width ratio is now at most 23/4. At a=2 the ratio is 23/4; at 3≤a≤9 use at most 30/8; for 10≤a≤31 use at most 232/1024.

Using 100 for both interior width ratios gives q²<575000 D(q). Since D(q)≤10q, first q<5,750,000 and hence D(q)≤10,000,000, giving q<2,400,000. If one interior exponent is repeated, its width ratio is at most 100/9: at 2≤j≤9, check odd primes below 10 with D=10, and use D(z)≤10z for z≥10. For j≥10 the extra digit in the exponent width is absorbed by z^(j−2)≥10. Hence 9q²<575000 D(q), giving first q<639000, then q<260000.

For repeated interior sites the first search fixes the repeated site and q, recovers the remaining site's integer value by an exact linear equation or an integer monotone search, and checks ordering, width and primality. It treats a repeated first interior site with singleton second site and a repeated second interior site with a free first site. The latter includes the case in which both are repeated. Its 158,219 possible repeated sites gave zero integer roots.

When both interior exponents are one, write T for the first code, R=D(r), and S=D(s). The prefix code is 10u+1 where u=10TRS+(10r+1)S+s. Modulo q² the fixed point equation requires
100D(q)u + 10D(q)+10q+2 ≡ 0.
The coefficient is a unit, so every width pair gives one arithmetic progression for u. Each finite digit interval was bounded using the least and greatest possible r and s, then filtered by the original position of each digit, the primes, and the exact product equality. Among 158,491 possible final primes, 2,771,095 intervals, and 6,367,819 congruent values, 440 produced valid ordered prime encodings. None gave equality.

The additional universal reverse replay treats both interior cases together. It uses an independent segmented prime roster and Hensel-lifts the congruence for the original prefix code from q to q², then enforces the exact last exponent via the Chinese remainder theorem. It directly decodes decimal strings at both interior positions, uses trial division on the recovered bases, and compares the integer product. All exponents up to 31 are visited whenever the repeated-site q bound permits; above it both interior exponents are known to equal one.

Run `node arity_four_runner.mjs` in this directory to reproduce every count. The numerical inputs are solely the explicit upper bounds proved above.
