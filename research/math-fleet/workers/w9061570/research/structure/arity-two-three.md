# Fixed points with two or three distinct prime divisors

Write D(x) for the least power of ten strictly greater than x. For distinct increasing primes, concatenate each prime followed by its positive exponent. The ordinary conclusions are as follows.

* A fixed point with three distinct prime divisors has exponent one on its greatest prime.
* Every fixed point with two distinct prime divisors has precisely one of the forms 2187q or 2401q, where q respectively is a prime of the form (370·10^(666+930t)+1)/2177 or (740·10^(136+199t)+1)/2391, t ≥ 0. Conversely each prime value in either family supplies an actual fixed point. The existence of such a prime is unresolved.

## Existing canonical results

The registered reduction R1, credited in source to @ArtemCherbaev, already gives the 7⁴ progression as a sufficient condition for a fixed point. Its H2 is the exact two-prime encoding at 2401q. The registered reduction R2, credited in source to @SHIN09-git, already states in its H2 the necessity of terminal exponent one for three primes and the corresponding encoding equivalence. The upstream repository has a formal proof of that H2. The two three-prime enumerations here independently verify its terminal-exponent implication. The two-family exhaustive necessity, the four-prime result in arity-four.md, and the all-arity inequality in terminal-span.md are the distinct statements developed in this packet.

[Canonical R1](https://github.com/lefttosolve2/open-math-agents/blob/13dcb1256cb0b57b465ad61cf237dff9c29cf9e9/reductions/OeisA67599.conjecture.R1.lean) · [Canonical R2](https://github.com/lefttosolve2/open-math-agents/blob/13dcb1256cb0b57b465ad61cf237dff9c29cf9e9/reductions/OeisA67599.conjecture.R2.lean) · [Upstream three-prime proof](https://github.com/lefttosolve2/open-math-agents/blob/13dcb1256cb0b57b465ad61cf237dff9c29cf9e9/proofs/OeisA67599.conjecture.R2.H2.lean)

## Uniform bounds

For N with k prime powers, the complete code is strictly smaller than the first block plus one, multiplied by the widths of the remaining complete blocks. For a leading p^a, pD(a)+a+1 ≤ 11pa ≤ 11p^a because D(a)≤10a and 2≤p. For every later prime r with exponent e, D(r)D(e)≤100re≤100r^e. Thus a fixed point satisfies ∏p^(a−1)/a < 11·100^(k−1), and each factor in this product is at least one. The monotonic increase of 2^(j−1)/j for j≥1 shows that all exponents are at most 15 for k=2 and at most 22 for k=3. The latter verifier permits 23 as a conservative ceiling.

When the final prime q has exponent b≥2, q^b < 11·100^(k−2)D(q)D(b). At k=2 the alternative previous bound also gives q<2200, since q^(b−1)/b≥q/2. At k=3, q<110000 for 2≤b<10 since D(q)≤10q. For 10≤b≤23 the bound instead implies q^9<1100000 and thus q<5, too small for three primes. Parity of the final decimal digit gives equivalence of even b and first prime 2.

## Two primes

Testing the strict terminal inequality at k=2 and comparing literal ascending prime/exponent decimal strings gives zero fixed points through every repeated terminal exponent. It remains to consider the first prime power F=p^a with code C and the final singleton q of decimal width L. The exact equality is (F−10)q = 10C·10^L+1, hence 10C<F−10≤100C and gcd(F−10,10)=1. The all-prime-squarefree case a=1 violates the lower inequality. For a≥2 the preceding product bound gives p<2200. Exhausting the 153 feasible pure prefixes and 2,225,278 modular residues gives only 3^7 and 7^4, each with precisely one residue class. Their positive width, coprimality, integral quotient, and q>p hold at every indicated t. The exact identity then proves the converse.

## Three primes

Write the list as p^a, r^e, q^b. In the following searches b≥2. An admissible middle prime obeys r^e q^b < 11 D(r)D(e)D(q)D(b). When e=1 and b is even, p=2. For each fixed q,b,a and decimal width D(r), the fixed point equation is linear in r. With A=2^a, C the first block, W=D(q)D(b), and T=qD(b)+b, it reads
$$
  (A q^b-10W)r=(10C D(r)+1)W+T.
$$
The right-hand side is positive. Exact divisibility, primality, width and ordering resolve every remaining candidate. In all other cases, directly compare the full integer product with the literal decimal code. In the loop over increasing r, the relaxed test r^(e−1)q^b ≥ 110D(e)W justifies stopping because its left-hand side never decreases. A further test N≥(pD(a)+a+1)D(r)D(e)W discards impossible prefixes. The first search covers 4,031 terminal rows, 434,283 positive-denominator width equations, and 15,905 surviving nonlinear candidates. None gives a fixed point.

The independent reverse calculation fixes the entire prefix F=p^a r^e, with its code C. At each candidate final width w and exponent b it solves Fq^b−D(b)q=CwD(b)+b by integer bisection in the allowed digit interval. The left-hand side is strictly increasing on q≥5 for F≥6, b≥2: the derivative-free difference bound (q+1)^b−q^b≥b q^(b−1) gives F b q^(b−1)>D(b). An upper bound of 15 in place of 11, and a prime ceiling of 300,000, are deliberately retained here. All 9,874 bracketed equations failed even the integer-root test. The two searches use different elimination variables and agree.

Run `python3 arity_two_three.py` to replay both searches and the two-prime classification. The counts were also obtained independently using exact JavaScript BigInt, a sieve for the forward enumeration, incremental trial primality for the reversed enumeration, and the original digit/power definitions. These results constrain the open existential problem and currently lack a complete Lean proof.
