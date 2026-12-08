# A finite sieve for the half-exponent of 2

Suppose that \(n\) is unitary perfect, 53 is its only repeated odd prime, and \(v_2(n)=2m\) with \(m\) odd. The possible values of \(m\), counted as distinct integers, have natural density zero. The proof gives an explicit bound for the number of such values up to any \(X\). It uses the existing divisor restriction that every positive divisor of \(m\) is 1 or 3 modulo 8.

The arithmetic input is a previously studied consequence of the two coprime Aurifeuillian factors of \(4^d+1\). See [the registered divisor lemma](https://github.com/lefttosolve2/open-math-agents/blob/450546fff16c5f55a60b24b8f7566d011410abf9/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H1.R1.lean) and [the filing treating sixteen possible repeated primes](https://github.com/lefttosolve2/open-math-agents/pull/106384). The counting argument below applies to every positive integer satisfying the divisor restriction.

## Why the residue restriction applies

The following specialization also explains which part of the cited arithmetic result is needed. The unitary divisor-product identity is \(\prod_{p^e\parallel n}(1+p^e)=2n\). If \(d\mid m\) is 5 or 7 modulo 8, then \(m/d\) is odd, so \(4^d+1\mid4^m+1\mid2n\). Write
\[
 A=2^d+1-2^{(d+1)/2},\qquad B=2^d+1+2^{(d+1)/2}.
\]
These are positive odd numbers with \(AB=4^d+1\). They are coprime because their difference is a power of two. For \(d=5\bmod8\) the pair \((A,B)\) modulo 15 is \((10,11)\), and for \(d=7\bmod8\) it is \((8,10)\), by periodicity of powers of two. Thus one factor \(U\) is 10 modulo 15 and the other \(V\) is 2 modulo 3. Since \(5^2\nmid n\), the coprime odd integers \(U/5\) and \(V\) are both prime to 5 and both 2 modulo 3. Each has a prime factor equal to 2 modulo 3. These primes are distinct, and at least one, say \(q\), differs from 53. The ordinary primes \(q\) and 5 both divide \(n\) exactly once, so \((q+1)(5+1)\mid 2n\). This would imply \(9\mid n\), contrary to 53 being the only repeated odd prime. This proves the required restriction.

## The sieve

Call primes congruent to 5 or 7 modulo 8 forbidden. Set \(M_0=1\). For each \(j\ge0\), multiply \(M_j\) by all forbidden primes \(p\le8M_j\) that do not divide \(M_j\), and call the result \(M_{j+1}\). Write \(\delta_j=\varphi(M_j)/M_j\). Then
\[
 \delta_j\le\frac4{j+4}.
\]

To prove this, fix \(M=M_j\) and let \(G\) be the set of newly included primes. In \(1,\ldots,8M\) there are exactly \(2\varphi(M)\) integers coprime to \(M\) that are 5 or 7 modulo 8. Indeed, each of the two classes modulo 8 combines with each invertible class modulo \(M\) exactly once, since \(M\) is odd. Each such integer has a forbidden prime factor. Its prime factors are odd, and products of residues from \(\{1,3\}\) remain in \(\{1,3\}\) modulo 8. Since the integer is coprime to \(M\), a forbidden factor belongs to \(G\). Counting the multiples of these primes gives
\[
 2\varphi(M)\le\sum_{p\in G}\left\lfloor\frac{8M}{p}\right\rfloor
 \le 8M\sum_{p\in G}\frac1p.
\]
Multiplicativity of the totient and nonnegativity of the factors now give
\[
 \frac1{\delta_{j+1}}=
 \frac1{\delta_j}\prod_{p\in G}\left(1+\frac1{p-1}\right)
 \ge \frac{1+\sum_{p\in G}1/p}{\delta_j}
 \ge \frac1{\delta_j}+\frac14.
\]
Since \(\delta_0=1\), induction proves the estimate.

## Uniform counting bound

Write \(A(X)\) for the number of integers in \([1,X]\) whose positive divisors are all 1 or 3 modulo 8. These integers are themselves 1 or 3 modulo 8 and coprime to every \(M_j\). Exactly \(2\varphi(M_j)\) classes modulo \(8M_j\) meet these two necessary conditions. Thus for every real \(X\ge1\) and every \(j\ge0\),
\[
 A(X)\le 2\varphi(M_j)\left(\left\lfloor\frac{X}{8M_j}\right\rfloor+1\right)
 \le \frac{X}{j+4}+2\varphi(M_j).
\]
First hold \(j\) fixed and let \(X\) grow, giving \(\limsup A(X)/X\le1/(j+4)\). Taking \(j\) arbitrarily large proves density zero. For the unitary-perfect application this counts possible exponents. A uniform upper bound for their sizes and finiteness of the unitary perfect numbers remain open.

## Lean verification

The [capstone](../../../lemmas/BinaryOddDivisorClasses.lean) proves the integer density-zero criterion for the full divisor-admissible set. All eleven proof modules were compiled from source in one empty directory under Lean 4.33.1 and replayed independently. The [full receipt](divisor-density-full.json) records the source hashes, commands, exits and named axiom audits. It can be reproduced with `python3 verification/erdos1052/binary-odd-divisor-classes/replay_density.py` using this Lean version. The [inclusive endpoint theorem](DensityClosedInterval.lean) proves the displayed finite bound on the exact interval from 1 through X. Further consequences include [arbitrarily large forbidden primes coprime to any given positive modulus](DensityFreshPrimes.lean) and [arbitrarily late gaps on every positive-step arithmetic progression](DensityGaps.lean).

The [application to realized half-exponents](ErdosHalfExponentDensity.lean) uses the merged arithmetic of @lettucrisp and is being verified separately in the canonical Formal Conjectures environment.
