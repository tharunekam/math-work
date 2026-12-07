# A periodic obstruction to the Mersenne alternative

For at least 76.6036610849 percent of all integer exponents e≥2, the number 2^e−1 fails the registered base-10 period condition. This gives an upper natural density of 23.3963389151 percent for exponents that can pass that condition. The percentage is an exact rational calculation rounded for display, with no upper bound on e.

## The prime witnesses

Write n=2^e−1. For an odd prime q put d=ord_q(2). If d divides e then q divides n. For q=5 this excludes n immediately. For q≠5 let t=ord_q(10) and let h be the order of 2 modulo the odd part of t, with h=1 for odd part 1. If 10^{n−1} is 1 modulo n, then t divides 2(2^{e−1}−1). Thus t is not divisible by 4 and h divides e−1.

A witness can rule out every e divisible by d when 4 divides t or gcd(d,h)>1. Otherwise every prime power P dividing h gives the necessary implication

    d divides e  ⇒  e is 1 modulo P.

The file mersenne_crt_witnesses.json records 184 necessary conditions on the base modulus L=lcm(1,2,…,97). A row [d,0,0,q] excludes multiples of d, and [d,p,P,q] requires e≡1 modulo the p-power P if d divides e. The additional 509 rows [r,q] give unconditional exclusions for exponents divisible by distinct primes r coprime to L. The checker recomputes primality, orders and every local implication. The tables supply proposed witnesses whose arithmetic can be checked independently.

## Exact counting

The Chinese remainder theorem identifies exponents modulo L with independent coordinates modulo its maximal prime powers. The checker assigns a coordinate at a time and combines its possible residues according to the conditions they satisfy. A condition is satisfied as soon as one required divisibility in its antecedent fails or its required consequent holds. A branch with a fully decided failed condition contributes zero. Counting the remaining branches with integer multiplicities yields exactly

    18524847901607293135488581415093534720000
    out of 69720375229712477164533808935312303556800

base residues. As a comparison the implementation directly enumerates all 720720 residues for a 15-clause subproblem and reproduces the weighted count of 287760 survivors.

For each additional prime r the nonzero residues give an independent surviving fraction (r−1)/r. Multiply the base fraction by these 509 rational factors, then subtract from 1. This is the density of an explicitly periodic set of exponents that fail the decimal hypothesis. Its period divides L times the product of those primes. The full exact numerator and denominator are in mersenne_crt_density.log.

Run `python mersenne_crt_density.py` in this directory. The checker also tests the original decimal modular power directly for every exponent from 2 to 256 rejected by the certificate. The remaining residue classes still require further analysis.
