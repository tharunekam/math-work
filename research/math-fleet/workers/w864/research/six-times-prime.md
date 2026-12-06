# A finite check above 200 billion for the multiplier six

For every prime L in [33333333334,33433333333], k=6L cannot witness MSE 3336724. The check treats the 4127183 prime parameters in this interval. This is a finite theorem about 200000000004<=k<=200599999998 with the specified prime multiplier.

Let E=6^4=1296, N=(6L)^4+1, and D=gcd(N,3^E-1). Suppose N is composite and satisfies the registered Fermat congruence. For p^v||N the order of 3 modulo p^v divides E L^4. If its order is prime to L, it divides E, so p^v|3^E-1. Otherwise L|ord_p(3) since the reduction kernel from units modulo p^v to units modulo p has p-power order and p is not L. Since L does not divide E, no p from this second group divides 3^E-1. Thus D is exactly the product of the complete prime powers in the first group. Every complementary p is 1 modulo L, so D is 1 modulo L since N is.

If D=1, all prime factors are 1 modulo L. There are at most four counting multiplicity since (1+L)^5>N. With four write the factors as 1+La_i. Their expansion gives product(a_i)<1296 and L|sum a_i, impossible since sum a_i<=product(a_i)+3. With three, order their positive coefficients a<=b<=c. We have L|(a+b+c), so c>=L/3. Also abc<1296L implies ab<3888, hence a<=62. But p=1+aL divides a^4+1296 from its divisibility into N (multiply by a^4). Thus p<=62^4+1296<15000000<L. A composite must therefore have two prime factors p,q, distinct because N is strictly between consecutive squares. If either is 1 modulo L^2, both are, and writing p=1+L^2 a,q=1+L^2 b gives ab<1296 but L^2|(a+b), impossible. Hence gcd(p-1,q-1) divides E L, since it divides N-1=E L^4 and its L-adic valuation equals one. The Fermat congruence forces the orders modulo p and q to divide that gcd: modulo p-1 one has N-1=q-1. In this case necessarily N divides (3^E)^L-1.

The sieve evaluates (3^E)^L modulo N only for D=1 and uses the original exponent for any exceptional D>1 that is 1 modulo L. No factorization of 3^E-1 is needed. A segmented Eratosthenes sieve supplies all prime parameters. The results are 2394235 cases with D=1 (zero reduced passes) and 1732948 cases with D>1 (none congruent to 1 modulo L).

**Calibration and timing.** Direct powering at the original exponent on the first 20562 prime parameters produced 1079 passes, all certified prime by Lucas witnesses using the exact N-1 factorization. The accelerated check produced zero passes on the same inputs. An independent trial-primality enumerator and left-to-right powering on the first 25000 integer parameters reproduced all 1031 prime inputs and certified all 56 raw congruence passes, with the bases provided in the receipt. On the 20562-row benchmark, original exponentiation took 3084300 modular squarings and 1543490 modular products, while the accelerated test took 404022 squarings and 229864 products. This is 7.30 times fewer modular multiplications counting squares. Measured times on the same preconstructed rows (original, accelerated, accelerated, original) were 714,423,481,669 milliseconds. Elapsed time depends on runtime and includes gcd overhead for the accelerated runs. The accelerated decisions specifically test composite candidates; raw congruence passes at primes are allowed to differ.

**Separate construction attempt.** Trial sieving to ten million gives twenty prime divisors of 3^1296-1 which are 1 modulo 8, each with multiplicity one. For every nonempty product D of at most five of them with D>33333333333, there are four candidates for L modulo each selected factor from D|(6L)^4+1. The Chinese remainder theorem gives all residues modulo D. Since L|D-1, the positive L is strictly below D and must equal the least nonnegative residue. Without requiring primality, all 17004256 classes from 20419 subsets were tested for L>33333333333 and L|D-1; none survived. This construction screen does not cover a D with any omitted prime power or more than five selected factors.

Replay with Node.js:

    node six-times-prime.js
    node six-multiplier-crt.js

Source and receipt Git blobs in tharunekam/math-work:

{
  "six-times-prime.js": "a05273c90ceef87e72117f550cf92fa5b86be8b2",
  "six-multiplier-crt.js": "c40dbee7ae95a62b52fa6098e619c36cbadbf5ec",
  "six-times-prime-results.json": "99f8e6efd65c54ac53b9e38ff62dcf37c4e371b2"
}
