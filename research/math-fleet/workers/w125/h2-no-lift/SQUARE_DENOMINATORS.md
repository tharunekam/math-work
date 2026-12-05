# Cyclic decimal words with two square denominators

Let a nonconstant cyclic decimal word have primitive length `w`. Retain leading zeros. Its absolute-difference word includes the wrap from the last digit to the first. Write `x,y` for the purely periodic fractions obtained from the two words, and suppose **both reduced denominators are squares**. Define `V` by

    V² = lcm(den(x),den(y)).

Then `V>509,384,817`, its greatest prime divisor is at least `56,598,313`, and `w≥377`. If the greatest prime is exactly `P=56,598,313`, then `P−1=56,598,312` divides `w`; the remaining support patterns all have `V≥31P`. No requirement on square classes of the numerator or on a finite prefix is used.

## Order and width

The [arbitrary-word theorem](DECIMAL_WORDS.md) gives

    w = ord_rad(V)(10).

For each width let `S(w)` be the product of precisely those primes whose squares divide `10^w−1`. Since `V²` divides the repunit difference, `rad(V)|S(w)`. Since `S(w)|10^w−1`, the intermediate order must equal `w`:

    w = ord_S(w)(10).

This identity alone eliminates every `2≤w≤376`. The [replay](joint-square-words.py) checks every product and evaluates each order directly from the [widths 1–100](../h2-screen/lucas100.json), [101–200](../runs/a087597/periods101-200/RESULT.md), and [201–376](../runs/a087597/periods201-376/RESULT.md) primality-certified factorizations.

| Order of ten modulo S(w) | 1 | 2 | 3 | 5 | 6 | 16 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Number of widths from 1 through 376 | 341 | 17 | 3 | 1 | 12 | 1 | 1 |

The only width equaling its order in this range is 1. For an arbitrary prime-power width `w=ℓ^k>1`, the order identity supplies a prime of order exactly `w` and valuation at least two in `10^w−1`. Independently, the [squarefree-part order theorem](../runs/a087597/cyclic-turns/FULL_ORDER.md) supplies a prime of order exactly `w` and odd valuation. These primes are distinct unless a prime of full order occurs to an odd exponent at least three.

## The largest prime

For `p^a∥V`, write `t_p=v_p(10^(p−1)−1)`. Lifting contributes `p^max(0,2a−t_p)` to the order modulo `p^(2a)`. By the order identity this power must divide the least common multiple of orders modulo the remaining distinct primes. In particular the largest prime in `V` satisfies `t_p≥2a`. The [exact prime sieve](README.md#exact-order-and-primitive-period) gives only 3, 487, and P as primes ≤509,384,817 with `t_p≥2`.

If 3 is largest then `t_3=2`, so `V|3` and the input is constant. If 487 is largest then `t_487=2` and its order is `486=2·3⁵`; the only other allowed prime is 3. Indeed the largest other prime `q>3` would have to divide 486 since it is not a base-ten Wieferich prime and no smaller prime can supply that factor. At 3 the inequality gives `2a≤2+5`. Consequently `V|27·487`.

For this case set `M=(27·487)²=172,896,201` and write `x=r/M`, enlarging its denominator if necessary. When 487 divides `r`, it divides `r` to exponent at least two, since the reduced denominator of `x` is square. Otherwise rotation to `r≡1 mod 487` is possible since ten generates the units there. This leaves 355,752 representatives. For each, both searches allow any difference numerator at modulus M.

* The forward search reads 31 digits of the input. The first 12 internal differences place the advanced output numerator in an interval of length less than one. There are 64 interval hits; every nonconstant hit disagrees by the 16th edge.
* Independently the backwards search reconstructs the last 17 input digits before the seam as `−r/M mod 10^17`. Their 16 internal differences uniquely determine any output numerator modulo `10^16>M`. Only the nine constant fractions `r=jM/9` for `0≤j≤8` survive. Each is confirmed across the seam in the forward direction.

The all-nines input is separately constant. An all-nines difference word would require alternating 0 and 9, with reduced input denominator 11, which is not a square. An all-zero difference word requires constant input. [Independent forward and reverse implementations](joint-square-words.py)

## Largest prime P and the first mixed pattern

With largest prime P, the [order-closure calculation](README.md#first-possible-largest-prime) applies unchanged to `V` and its exponents: it only uses the no-lift inequality, the Wieferich sieve and the listed prime orders. There are 252 arithmetic patterns before testing the actual words. The full order modulo P is `P−1`.

The [pure-P check](../h2-orbits/README.md#pure-denominator-56598313) already checked all normalized unit inputs and unrestricted outputs. Nonunit inputs are constant since their reduced denominators are squares. For `V=3P`, if `P|r` at modulus `9P²`, then the input denominator divides 9 and the input is again constant. Otherwise rotate until `r≡1 mod P`. Because the input denominator is square, `r mod 9` is either zero or a unit. If the residue is 1, 4 or 7, replace every input digit with its nine-complement, then rotate by `(P−1)/2` positions. Complementing negates the fractional residue without changing any cyclic absolute difference. The additional rotation restores residue one modulo P because ten is primitive there, and it leaves the complemented residue unchanged modulo 9. Consequently every admissible input has a representative in one of the four residue classes `0,2,5,8 mod 9` at the normalized phase. These are precisely the four classes in the [two-direction 3P check](README.md#verification-of-the-first-mixed-cases); its tests on the paired difference imposed no square-class restriction. All four fail.

The exact order-closure enumeration excludes `9P` arithmetically. Of the remaining 250 supports with largest prime P the least is `31P`. If a different prime larger than P is largest, then the exact prime sieve shows that it already exceeds `9P=509,384,817`. This proves the bounds.

## Consequence for rational polynomial indices

Suppose a rational index polynomial `A(X)` gives infinitely many nonnegative triangular pairs on decimal powers. On a fixed infinite stable progression let `H(X)` be the polynomial for the difference output, so `8H(X)+1=S(X)²` over the rationals. Write `C(X)=(S(X)−1)/2`; then `H=T(C)`, where `T(n)=n(n+1)/2`. The values of C might use the negative triangular root, which gives the same denominator as the other root `−1−C`.

At the integral values along this progression the rational number `S(10^k)` has odd integer square, hence is an odd integer. Thus A and C have integer values along the sequence, and their constants `γ=A(0),δ=C(0)` are integral at both two and five. Their triangular values have exact reduced denominators `den(γ)²` and `den(δ)²`. The [10-adic trailing-digit argument](../polynomial/secondary-leading/CONSTRUCTIVE_WALKS.md#the-constant-term-of-an-arbitrary-polynomial) identifies the ordinary recurring input fraction and its cyclic differences with these two denominators after stripping finite digits and reversing the common orientation.

If the recurring input is constant, its reduced denominator divides 9, so `den(γ)|3`. Its differences are eventually zero, so `H(0)` and `δ` are integers. Otherwise the theorem above applies with

    V = lcm(den(γ),den(δ)),    w = ord_(den(γ)²)(10).

In particular every infinite polynomial family satisfies one of two alternatives: **its input constant has denominator 1 or 3 and its output-index constant is an integer**, or **their joint denominator is greater than 509,384,817, has a prime ≥56,598,313, and the recurring input has period at least 377**. The large-prime statement concerns the joint denominator; the period statement concerns the input constant alone. These are necessary restrictions. They do not settle the catalogue conjecture.
