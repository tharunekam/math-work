# A larger odd-parameter range for a prime-power inert part

Let `p≡3 (mod 4)` be prime and `d=pᵃ` for a positive exponent `a`. Write `D=d²`. For any positive odd `e` with **`e⁴≤D³`**, set `k=(2de)²+1` and `u=Dk`. Suppose `A=2u²−1` is prime and every positive complementary divisor pair of `AQ`, with `Q=2u²+1`, has square sum. Then `Q` is prime.

Suppose `Q` were composite. The ordinary descent takes its smallest prime divisor `B` and writes `Q=BC` with `1<B<C`. It gives an integer `X` with `B(2DX)²=B²+4u⁴−1`. Thus `4D²` divides `B²−1`. The odd numbers `B,D` are coprime, and `gcd(B−1,B+1)=2`. Since `D²` is a power of the odd prime `p`, it divides one of `B−1,B+1`. The divisible number is positive and even. Its quotient by odd `D²` is therefore at least two, giving `B≥2D²−1`. [Integer descent](../../../number/A235334-prime-smaller-factor-descent.md)

The same descent gives `0<Bz<k²`, `|Dj|<k`, and `k²g=z²+4j²` with `g>0`. Hence

\[
 g < \frac{k^2}{B^2}+\frac{4}{D^2}.
\]

Here `k=4De²+1`. The size hypothesis gives `e²≤D²`. As `D≥9`,

\[
 k^2 \le 16D^5+8D^3+1 <17D^5,
 \qquad B\ge2D^2-1\ge \tfrac32D^2.
\]

It follows that `g<(68/9)D+4/D²<8D+1`. The parity refinement gives `g≡8D+1 (mod 16D)` because `D,e` are odd. This contradicts the least positive representative `8D+1`. [Parity refinement](PROOF.md)

For instance, `d=81=3⁴`, `e=185`, `D=6561`, `k=898200901` and `u=5893096111461`. This lies outside the general range `e⁴<2D`. Both `69457163557833517871109041` and `69457163557833517871109043` are prime, so the two positive factor pairs of their product up to interchange again have square sums. Here `⌊k/D⌋=136900`. The standard-library script verifies all four arithmetic parameters, both recursive primality proofs and both complementary square sums. [Certificate](prime-power-example.json) · [Checker](check_prime_power_example.py)

This is an ordinary proof for the stated subfamily. It uses the single-prime support of `D` to improve the allowed range of `e`. The Lean file for the general odd family has the different antecedent `e⁴<2D`.
