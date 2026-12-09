# Two prime factors at level 19 of the repeated-257 branch

Let \(n>0\) be unitary perfect. Assume \(5\mid n\), that 257 is its unique odd prime whose square divides \(n\), and that \(v_2(v_{257}(n))=19\). Put

\[
x=257^{2^{18}},\qquad Q=(x^2+1)/2.
\]

Assume for this section that \(Q=pq\) with distinct primes \(p<q\). Then \(p+1\) and \(q+1\) each have an odd prime divisor outside \(\{3,5,257,p,q\}\), and these two new primes are distinct. This supplies a lower bound on the ordinary prime support in the semiprime case. The uniform bound on \(v_2(n)\) required by the registered H1 remains open.

## Divisibility inherited from the unitary balance

The identity \(\prod_{r\mid n,\ r\ {\rm prime}}(1+r^{v_r(n)})=2n\) supplies the divisibility and multiplicity arguments below. Write \(v_{257}(n)=2^{19}t\) with \(t\) odd. The odd-power sum factorization gives \(2Q\mid 257^{v_{257}(n)}+1\mid 2n\), so \(Q\mid n\). This \(Q\) is odd and coprime to 257. Thus every prime dividing \(Q\) occurs to exponent one in \(n\). Its multiplicative order for base 257 is precisely \(2^{20}\), since the \(2^{19}\)-th power is \(-1\) modulo that prime. Consequently \(p,q\equiv1\pmod {2^{20}}\), so both \(P=(p+1)/2\) and \(R=(q+1)/2\) are odd.

Since 5 is simple, its component \(5+1\) supplies the only factor of 3 that can occur in \(2n\). Indeed, \(3\mid n\) follows from that same component, and \(3^2\nmid n\) by uniqueness of the repeated odd prime. Every simple odd prime divisor of \(n\) other than 5 is therefore 1 modulo 3, except for the prime 3 itself. In particular \(p,q,P,R\equiv1\pmod3\).

## Coprime successors and their possible prime factors

If an odd prime \(r\) divides both \(P\) and \(R\), the distinct terms \(p+1\) and \(q+1\) give \(r^2\mid 2n\), so \(r=257\). This would give \(Q=pq\equiv1\pmod {257}\), contradicting \(2Q=257^{2^{19}}+1\equiv1\pmod {257}\). Hence \(\gcd(P,R)=1\).

Also \(Q\equiv1\pmod5\), since \(257\equiv2\pmod5\) and \(4\mid 2^{19}\). If one of \(p,q\) were \(-1\pmod5\), the other would be too, contradicting coprimality of \(P\) and \(R\). Neither \(P\) nor \(R\) is divisible by 3 or 5. In each, the exponent of 257 is even. To see this, all remaining prime factors divide \(n\), are distinct from \(3,5,257\), and are 1 modulo 3. Both successors are 1 modulo 3 and \(257\equiv-1\pmod3\).

## A root cannot have a pure 257-power successor

For any prime \(r\mid Q\), suppose \((r+1)/2=257^s\). Then \(s>0\) and \(s<2^{19}\) by \(r\leq Q\). As \(2^{20}\mid r-1\), one has \(2^{19}\mid257^s-1\). Write \(s=2^vh\) with \(h\) odd. Factoring the difference of powers gives \(v_2(257^s-1)=8+v\). The odd factor \(h\) leaves the valuation unchanged, while each squaring adds exactly one since all intermediate powers of 257 are 1 modulo 4. It follows that \(11\leq v\leq18\).

Modulo \(r\), raise \(2\cdot257^s=1\) to \(2^{19-v}\). The resulting power of 257 is \((257^{2^{19}})^h=-1\). Hence \(r\mid 2^{2^{19-v}}+1\leq2^{256}+1\). But \(r=2\cdot257^s-1>2^{16384}\), since \(s\geq2^{11}\). This is impossible.

## A connection between the two roots requires a new prime

The smaller root has \(1<P<p<q\). Its half-successor must have a prime divisor outside \(\{3,5,257,p,q\}\), since only a pure 257 power could avoid doing so.

For the larger root, suppose all prime divisors of \(R\) belong to that same set. The preceding results force \(p\mid R\), and \(p\) can occur only once since it is simple in \(n\) and \(q+1\mid2n\). The even exponent of 257 would then give \(q+1=2p z^2\) for a positive integer \(z\). Using \(2pq=x^2+1\) yields

\[
x^2=(2pz)^2-(2p+1).
\]

This lies strictly between \((2pz-1)^2\) and \((2pz)^2\), since \(4pz-1>2p+1\) for \(p\ge3\), \(z\ge1\). Thus \(R\) also has an outside prime divisor. The new prime for \(R\) differs from the one for \(P\) by their coprimality. The general square-gap implication and its specialization to \(b=257,\ k=18\) are in the companion source.

## Prior work and scope

The canonical reduction by @jannces introduced the level-19 positive and negative binary-divisibility siblings, reusing the unitary-product identity and the simple-prime lemma of earlier contributors. @Krgrocon's preceding reduction excludes specified factors of the odd part of the 257 exponent at several levels. Its level-19 example needs the additional multiplier 13. The separately merged level-22 proof forces a prime-divisor chain through 71. Those certificates do not assert the level-19 semiprime successor result above. [Registered sibling split](https://github.com/lefttosolve2/open-math-agents/pull/84442) · [Previous dyadic exclusions](https://github.com/lefttosolve2/open-math-agents/pull/51902) · [Level-22 proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R2.H2.lean)

At the December 9, 2026 lookup, FactorDB recorded the full number as 2 times one 1,263,499-digit cofactor. It assigned that cofactor status U and supplied no proper odd divisor. The semiprime argument is conditional on a hypothetical witness and the factor count. Its square-gap implication is formalized in Lean. The remaining implications here are mathematical arguments. [Full FactorDB entry](https://factordb.com/index.php?id=1100000009069372600) · [Odd cofactor entry](https://factordb.com/index.php?id=1100000014815547428)
