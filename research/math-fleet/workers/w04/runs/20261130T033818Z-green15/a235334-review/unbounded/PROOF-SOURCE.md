# An A235334 endpoint implication with unbounded cofactor ratio

Let `t ≥ 2` be an integer whose odd prime divisors are all 3 modulo 4. Set

\[
 T=6t^2,\qquad D=T^2,\qquad L=6t+24t^3,\qquad k=L^2+1,\qquad u=Dk.
\]

**Theorem.** Suppose `A = 2u² − 1` is prime and the sum of every positive complementary divisor pair of `n = (2u² − 1)(2u² + 1)` is a square. Then `Q = 2u² + 1` is prime. The ratio of the split-prime part of `u` to its entire remaining part is unbounded on this family of parameters. There is an explicit member with both normalized factors prime and every complementary divisor sum square.

Every odd prime of `D` is 3 modulo 4. Since `L` is even, `k` is odd. A prime dividing `L² + 1` cannot divide `L` and admits a square root of `−1` modulo that prime. Fermat's little theorem therefore makes it 1 modulo 4. In particular `D` is the product of the entire 2-power and all the prime powers of `u` above primes that are 3 modulo 4. The factor `k` has only primes that are 1 modulo 4. Direct expansion gives

\[
 \frac{k}{D}=16t^2+8+\frac1{t^2}+\frac1{36t^4}.
\]

Taking `t` to be successive powers of two gives arbitrarily large ratios. The statement about the parameter ratio uses this infinite parameter set. The proof of the implication does not require a claim about how often the two normalized factors are simultaneously prime.

## Proof of the implication

The general integer descent under the stated primality and complementary-pair hypotheses shows that composite `Q` would give a positive integer `g` with

\[
 g\equiv k^2\pmod{8D},\qquad 0<g<\frac{k^2+16}{4D^2}.
\]

In that descent `g = 2v² − k²` and `v = εk + 2Dj`, where `ε = ±1`, which gives the congruence directly. The upper bound comes from the two complementary square sums and their common multiple `2D`. [Full ordinary descent proof](../../number/A235334-prime-smaller-factor-descent.md)

Here `k = 36t² + 288t⁴ + 576t⁶ + 1`. The middle two nonconstant terms with powers four and six are `8D` and `16t²D`. Thus `k ≡ 6T+1 (mod 8D)`, so

\[
 k^2\equiv 36D+12T+1\equiv 4D+12T+1\pmod{8D}.
\]

Since `T ≥ 24`, this residue lies strictly between `4D` and `8D`. On the other hand `t ≥ 2` gives `L ≤ 27t³` and `k ≤ 730t⁶ < 864t⁶ = 4T³`. The two sides of the last strict inequality are positive integers and `k ≥ 8`. Hence `k²+16 < (k+1)² ≤ (4T³)² = 16D³`. The upper bound forces `0 < g < 4D`. The congruence requires a positive `g` to be at least `4D+12T+1`. This proves the theorem by contradiction.

## A certified nonvacuous instance

Take `t = 5852 = 2²·7·11·19`. This gives `D = 42220149867979776`, `k = 23133875525672369502090817` and `u = 976715691721076862346315635085751871316992`. The integer part of `k/D` is 547,934,472. The attached certificate proves that both `A = 2u²−1` and `Q = 2u²+1` are prime. The positive complementary pairs of their product are `(1,n)` and `(A,Q)` up to interchange. Their sums are `(2u²)²` and `(2u)²`. Thus this member satisfies all the hypotheses of the implication. [Exact parameters and primality certificates](example.json)

The checker uses trial division up to 10,000 and fifteen larger recursive primality certificates. For each number `N` certified by recursion it verifies a factored `F` dividing `N−1` with `F² > N`. For each prime `q` dividing `F` it checks a witness `a` with `a^(N−1) ≡ 1 (mod N)` and `gcd(a^((N−1)/q)−1,N)=1`. If `r` is any prime dividing `N`, the order of `a mod r` divides `N−1` and `r−1`, and does not divide `(N−1)/q`. Thus the full `q`-power in `N−1`, in particular the selected `q`-power in `F`, divides `r−1`. It follows that `F` divides `r−1`, hence `r > √N`. A composite `N` cannot satisfy this for every prime divisor. Recursion checks every prime factor invoked by this argument. Running `python3 check_example.py` in this directory rechecks the certificate and both square sums using the Python standard library. [Independent exact checker](check_example.py)

The general descent input and this corollary are ordinary mathematical proofs. The submitted H2 asks about all admissible `u`. This result covers the displayed parameter family.
