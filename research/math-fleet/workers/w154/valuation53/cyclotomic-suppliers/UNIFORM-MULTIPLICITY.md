# A uniform upper bound for the number of prime factors of the binary half-exponent

Let n be unitary perfect, with 53 its unique repeated odd prime. Write v₂(n)=2m with m odd and E=v₅₃(n). Let Ω count prime factors with multiplicity and ω count distinct primes. Then

* **ω(m)≤1+log₂(E+1)** at every positive exponent E.
* An elementary argument gives **Ω(m)=O(E/log(E+1))**.
* There are effectively computable absolute constants C₀ and δ>0 such that **Ω(m)≤C₀(E+1)^(1−δ)**. This last assertion uses Matveev's lower bound for two logarithms.
* For **1≤E≤2⁴⁰⁹⁶**, independently certified rational approximants give the explicit bound **Ω(m)≤432√E+(5/2)log₂(E+1)+15**. The sharper exact result at E=262144 is τ(m)≤13. [First-level theorem](MERSENNE-TERMINAL.md)

These estimates apply with no upper cutoff on the prime factors of n or m. The theorem controls the number of prime factors of m and does not supply a uniform upper bound on their sizes.

## Squarefree parts and charges

Use the [cyclotomic supplier partition](CYCLOTOMIC-SUPPLIERS.md). The set S₁={5,3} has weight 8/5. The product of the weights of any other supplier parts is strictly less than 5/4. The sum of their excesses above one is consequently strictly less than 1/4. Each part has a nonnegative integral 53-adic charge T_d, and the sum of these charges is at most E.

Suppose m>1. Among its squarefree divisors exactly 2^(ω(m)−1) have an odd number of distinct prime factors. Their normalized cyclotomic factors R_d lie strictly between 3/4 and 5/6. Indeed the two centers are 4/5 and 13/16, multiplied by at most Q=3932160/3932159 in either direction. This approximation uses only 5∤m and 7∤m and is independent of E. If such a part has T_d=0, its dyadic multiple R_d W(S_d) is an integral power of two in (3/4,25/24), hence equals 1. This forces W(S_d)>6/5. Two such parts would have product greater than 36/25>5/4. Thus at least 2^(ω(m)−1)−1 different parts contribute a positive charge, proving the first assertion. The case m=1 is immediate.

Write c for the number of **charged repeated prime-power indices** d=qʲ∣m with q≥11, j≥2 and T_d>0. The exact Mersenne terminal argument implies

    Ω(m) ≤ 2ω(m)+2c.

Indeed if qᵇ∥m, every positive even j−1≤b−1 forces T_d>0: q^(j−1) is 1 modulo 3 and the necessary Mersenne exponent 2q^(j−1)+1 would be composite. Thus b≤2+2 times the number of charged repeated parts for q. The possible prime 3 occurs at most once, and 5 and 7 cannot occur. The terminal argument also strengthens this count for primes q≡1 (mod 3). [Exact terminal proof](MERSENNE-TERMINAL.md)

## A gap around 1

For an integer T≥1 define Δ(T) to be the minimum of 1/4 and |53ᵗ/2ᵏ−1|, for 1≤t≤T and integers k such that 1/2≤53ᵗ/2ᵏ≤2. It is positive by unique factorization. Let H=⌈log₄(2/Δ(T))⌉. In a charged repeated part put s=q^(j−1), X=4ˢ and R=(1+X^(−q))/(1+X^(−1)). Its dyadic multiple y=R W(S_d) satisfies 1/2<y<2. If s≥H and T_d≤T then y≥R>1−X⁻¹≥1−Δ(T)/2. The definition of Δ(T) forces y≥1+Δ(T), whence W(S_d)−1≥Δ(T). The total excess bound pays for at most 1/(4Δ(T)) such parts.

Small values s<H occur at most H times, since q^(j−1) uniquely determines the prime base and the positive exponent j−1. The remaining charges t>T occur at most E/(T+1) times. Hence

    Ω(m) ≤ 2ω(m) + 2H + 1/(2Δ(T)) + 2E/(T+1).             (1)

Integrality alone gives Δ(T)≥1/(2·53ᵀ): if y is in the prescribed interval then its denominator 2ᵏ is at most 2·53ᵀ. Consequently H≤3T+1, since 4^(3T+1)≥4·53ᵀ. Taking T to be the integer part of log₅₃(E)/2 for E≥53² proves the elementary asymptotic estimate.

For the power saving apply Matveev's two-logarithm theorem to t log(53)−k log(2). This is nonzero, both coefficients are nonzero, the number field is rational, and |k|≤1+6T. In Theorem 1 of the source below take log A₁=4, log A₂=1, b₁=t and b₂=−k. With C=8·30⁶·3⁶ one obtains |t log(53)−k log(2)|>(7 exp(1)(T+1))^(−C). Since the derivative of log on [1/2,2] is at most two, Δ(T)≥(7 exp(1)(T+1))^(−C)/2. In (1), H=O(log(T+1)). Choosing T equal to the integer part of (E+1)^(1/(C+1)) proves the assertion with δ=1/(C+1). This exponent is small. The argument for the finite range below gives concrete constants. [Matveev's estimate, Theorem 1 in Evertse's notes](https://pub.math.leidenuniv.nl/~evertsejh/linearforms.pdf#page=1)

## Explicit finite range by rational approximation

Let α=log₂53. Suppose coprime integers p,Q satisfy |α−p/Q|<1/Q². For every integer k and 1≤t≤Q/2 one has |tα−k|≥1/(2Q): the rational numerator tp−kQ is a nonzero integer, and the approximation contributes strictly less than t/Q². Thus whenever 1/2≤y=53ᵗ/2ᵏ≤2,

    |y−1| ≥ |log y|/2 ≥ (log 2)/(4Q) > 1/(8Q).

Use the same partition into small s, small nonzero t and large t as above, taking 4ˢ≥16Q for the small-t cost. With at most 2Q parts in the small-t category and at most 2E/Q large-t parts, this gives

    Ω(m) ≤ 2ω(m) + 2⌈log₄(16Q)⌉ + 4Q + 4E/Q.              (2)

The estimate remains valid when Q=1 and the small positive exponent range is empty. For consecutive certified denominators on opposite sides of √E, choose the one nearer to √E on a logarithmic scale. If their ratio is at most A, then √E/√A≤Q≤√A√E and Q+E/Q≤(√A+1/√A)√E. The following exact integers A cover all successive denominators up to the first one reaching the required endpoint.

| Upper bound on E | A |
|---|---:|
| 2³² | 13 |
| 2⁶⁴ | 26 |
| 2¹²⁸ | 29 |
| 2²⁵⁶ | 59 |
| 2⁵¹² | 102 |
| 2¹⁰²⁴ | 208 |
| 2²⁰⁴⁸ | 11354 |
| 2⁴⁰⁹⁶ | 11354 |

In (2) use 2⌈log₄(16Q)⌉≤6+log₂ Q and the bound on ω(m). For A=11354, √A+1/√A<108 and (log₂A)/2<7. These inequalities give the announced numerical estimate.

The Python program brackets log 2 and log(53/32) by summing exact rational terms rounded individually on a 4352-bit grid, with an explicit geometric tail. The JavaScript replay instead brackets log(4/3), log(3/2) and log(64/53) on a 4608-bit grid by a rounded recurrence. Each implementation derives consecutive convergents by comparing the integer partial quotients of both enclosure endpoints. Each verifies coprimality or a unit determinant and the strict approximation inequality at both endpoints for every convergent. The two programs agree on the digest of the full sequence of 1189 denominators, on its last denominator, on the worst adjacent pair, and on every table entry.

Run `python3 verify_log_windows.py` and `node replay_log_windows.mjs` and compare both outputs to `uniform-log-windows.json`. These are mathematical and computational checks. The combined theorem has not been formally checked in Lean.
