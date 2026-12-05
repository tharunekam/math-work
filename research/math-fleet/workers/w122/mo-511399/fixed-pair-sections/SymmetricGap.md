# Symmetric pairs with bounded difference, at all heights

For positive integers \(A<B\), set \(H=(1+A^2)(1+AB)(1+B^2)\). No square \(H\) occurs with \(B-A\le 200000\), without any upper bound on either coefficient. Separately, no square occurs with \(A\le 200000\), without an upper bound on \(B\). These claims concern the symmetric exception to the two-mark conic argument in this directory. The original six-input problem remains open.

## An explicit bound for every difference

If \(A,B\) have opposite parity, only one of the three factors has odd 2-adic valuation, so the product cannot be a square. Write \(B-A=2k\), \(m=A+k\), \(L=k^2-1\), and \(X=m^2-L=1+AB\). Then \(H=X(X^2+4k^2)\). Set
\[
 C=3k^4+10k^2+3,\qquad E=2m^3-3(k^2-1)m.
\]
The identity
\[
 4H-E^2=Cm^2-4(k^2-1)(k^2+1)^2
\]
proves the uniform bound \(4m<C+4\). In fact, if \(4m\ge C+4\), then \(m\ge2k^2\), \(m^2\ge4k^2\), and \(C>(k^2+1)^2\). The right side is strictly positive. Subtracting it from \(2E\) gives
\[
 (4m-C)m^2-6(k^2-1)m+4(k^2-1)(k^2+1)^2\ge 0.
\]
Hence \(E^2<4H<(E+1)^2\), which precludes a square. The source in `SymmetricGap.lean` verifies the equation and the bound in Lean 4.33.1. A fresh import of `W122.SymmetricGap.gapBound` reported only `propext`, `Classical.choice`, and `Quot.sound`.

## Exhausting the remaining interval

Let \(t\) be the positive squarefree part of \(X\). A prime dividing \(t\) must divide \(2k\), since it would otherwise occur to odd order in just one factor of \(X(X^2+4k^2)\). If an odd prime \(p\mid t\) divides \(k\), then \(m^2\equiv-1\pmod p\), so \(p\equiv1\pmod4\). When \(k\) is even and \(m\) is odd, \(A,B\) are odd and congruent modulo four. Each factor in \(H\) then has valuation one at two. For even \(k\) only even \(m\) need be considered, in which case \(X\) is odd.

For each admissible \(t\), enumerate
\[
 m^2-tz^2=k^2-1,\qquad k<m\le\lfloor(C+3)/4\rfloor.
\]
For \(k=1\), the equation reduces to the impossibility of \(m^4+4\) being square at \(m\ge2\). For \(t=1\), factor a difference of squares. Otherwise put \((m,z)=g(u,v)\) with \(\gcd(u,v)=1\) and \(N=(k^2-1)/g^2\). Then \(v\) is invertible modulo \(N\), so \(r=u/v\pmod N\) satisfies \(r^2\equiv t\pmod N\). The reduced fraction \((u-rv)/(Nv)\), written as \(p/v\), satisfies
\[
 \left|\frac{p}{v}-\frac{\sqrt t-r}{N}\right|
   =\frac1{v(u+v\sqrt t)}<\frac1{2v^2}.
\]
Legendre's criterion puts it among the continued-fraction convergents. The files enumerate all \(g\), modular roots and convergents up to the explicit bound. Each retained \(m\) is tested using the integer square root of \(t(X^2+4k^2)\).

The 200 disjoint blocks in `symmetric-gaps-100000.jsonl` cover \(1\le k\le100000\). Their 329,546 norm branches produced 4,242,237 norm roots and 4,142,238 tests with \(m>k\). No test yielded a square. The JavaScript implementation uses exact integer arithmetic for all convergents and square tests. Its small modular arithmetic uses integer-valued numbers bounded safely below \(2^{53}\) for this parameter range. The Python implementation uses independent SymPy modular roots and Python integers. It reproduced all 200 JavaScript blocks exactly, including the maximum retained midpoint in each block. The largest tested midpoint was 74,614,807,458,318,373,068. Run either implementation from this directory.

```sh
node symmetric_gap.mjs 1 100000
python symmetric_gap.py 1 100000
lean -o SymmetricGap.olean SymmetricGap.lean
```

## An independent bound on the smaller coefficient

The proof in `SymmetricSieve.md` treats \(A\le10000\), including the exceptional rank-zero curve at \(A=1\). Its negative-Pell congruence argument also treats every \(10001\le A\le200000\). There were 2,036,944 squarefree divisor fibers here. Of these, 383,045 had no solution to the negative Pell equation, and finite recurrence-period intersections eliminated the other 1,653,899. Each 500-coefficient block is recorded in `symmetric-200000-blocks.txt.gz`. The bounded-residue variant of the original checker computes the fundamental negative-Pell numerator modulo the least common multiple of the sieve moduli throughout its continued-fraction loop. This preserves all of the modular recurrences without forming enormous Pell solutions. It independently reproduced the initial 10,000-`A` exceptional list.

```sh
g++ -O3 -std=c++17 symmetric_period_residues.cpp -lgmpxx -lgmp -o symmetric_period_residues
./symmetric_period_residues 10001 200000 499
```

An integral seed for the two nonpolynomial sections imposes an additional divisibility. With \(f=\operatorname{sf}(1+A^2)\) and \(g=\operatorname{sf}(1+B^2)\), it requires \(1+Ac\in[g]\) and \(1+Bc\in[f]\). A prime in exactly one of \(f,g\) divides \(1+AB\). Combining this with \(1+A^2\) or \(1+B^2\) shows that \(A\equiv B\) at that prime. A common prime divides both seed expressions and \(c\) is invertible modulo it. Thus \(\mathrm{lcm}(f,g)\mid B-A\). The two finite computations above required only square \(H\) and also cover unseeded pairs.

When the seeded pair is odd, \(v_2(1+AB)\) is positive and even, since both \(1+A^2\) and \(1+B^2\) have valuation one. Hence \(A,B\) are opposite modulo four, and the seed \(c\) must be odd. Exactly one of \(1+Ac,1+Bc\) is divisible by four. Its valuation is odd and therefore at least three. In the other factor the odd part is one modulo four, since the odd primes of \(f,g\) are one modulo four and odd squares are one modulo eight. It follows that the two products \(Ac,Bc\) are respectively minus one and one modulo eight, in one order. Thus \(A+B\equiv0\pmod8\) and \(16\mid1+AB\).
