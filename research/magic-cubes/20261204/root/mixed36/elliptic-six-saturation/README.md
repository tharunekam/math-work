# Rational images on the full rank-one saturation

Use the [marked models](../elliptic-six-models/README.md) \(A_h/K\) for \(h=57,868\), and write \(Q=Q_h\). Define
\[
 \operatorname{sat}(Q)=\{S\in A_h(K): dS=nQ\text{ for some integers }d>0,n\}.
\]
**The rational projective images \(v=x/x(Q)\) on \(\operatorname{sat}(Q)\) come only from \(O,Q,-Q\).** In particular the only finite rational image on this entire subgroup is 1. This statement has no height or subgroup-index bound. If the auxiliary \(K\)-rank is one, this saturation is the full \(K\)-group and hence the rational-image result on that auxiliary is exhaustive. A rank-one upper bound is not assumed.

The proof uses the [projective local certificate](../elliptic-six-cyclic-control/README.md). Recall its relevant data:

| \(h\) | split \(p\) | \(L\) | reduced group order at each embedding | potentially exceptional primes |
|---:|---:|---:|---:|---|
| 57 | 1117 | 117 | \(1053=3^4\cdot13\) | \(3,13,1117\) |
| 868 | 613 | 63 | \(567=3^4\cdot7\) | \(3,7,613\) |

**Torsion.** At \((37,\eta\bmod37=13)\), both curves have good reduction of order 37. Injectivity of prime-to-37 torsion on good reduction excludes every prime except 37. At \((11,10)\) for \(h=57\) the reduced group has order 12, and at \((5,2)\) for \(h=868\) it has order 6. These good reductions exclude 37-primary torsion. Thus \(A_h(K)\) is torsion-free.

**Indivisibility.** For \(h=57\), direct counting in the reduced group at \((1117,545)\) finds no point mapped to \(Q\) by multiplication by 3 or 13. For \(h=868\), the same holds at \((613,26)\) for 3 or 7. In particular \(Q\notin\ell A_h(K)\) for these primes \(\ell\). The complete counts for all three embeddings are in result.json.

The marked point is also indivisible by the certificate prime \(p\) in \(A_h(K)\). Indeed suppose \(Q=pT\), so \(LQ=pLT\). Since \(LQ\) reduces to the identity and multiplication by \(p\) is invertible on each reduced group, \(LT\) belongs to the formal kernel \(A_1\). In its integral parameter \(z=-x/y\), multiplication by \(p\) takes \(p\mathbf Z_p\) into \(p^2\mathbf Z_p\) (its linear term is \(pz\) and the higher terms have integral coefficients). Yet the projective certificate gives \(v_p(z(LQ))=1\).

**Passage to the closure.** For \(S\in\operatorname{sat}(Q)\) choose \(dS=nQ\) with \(d>0\) minimal. Torsion-freeness gives \(\gcd(d,n)=1\). If \(\ell\mid d\), this equality implies \(Q\in\ell A_h(K)\) by Bezout's identity. Consequently \(d\) is coprime to \(p\) and to every displayed reduced group order.

For each \(k>0\) choose an integer \(u_k\) with \(du_k\equiv n\bmod Lp^k\). On the product of the three \(p\)-adic curves, \(d(S-u_kQ)\) is in \(p^k A_1\) in every component. Multiplication by \(d\) is invertible on each reduced group; on \(A_1\) it is an automorphism preserving every formal filtration subgroup, since \(d\) is a \(p\)-adic unit. Hence \(u_kQ\to S\) in all three embeddings. Thus \(S\) lies in the local closure of \(\langle Q\rangle\).

The local certificate excludes every point of this closure with rational \(v\) except the images of \(O,\pm Q\). Explicitly, each closure class is \(aQ+[t](LQ)\) for some integer \(a\bmod L\) and one \(t\in\mathbf Z_p\), where the same \(t\) applies in all three embeddings by continuity. Agreement modulo \(p\) requires \(a=0,1,-1\). For \(t\ne0\), the unequal pole units or unequal normalized first derivatives of the three embeddings exclude a rational image, just as for integer \(t\). Therefore \(S=O,Q,-Q\) in the local group, and the embedding of \(A_h(K)\) is injective. This proves the stated result.

The additional finite-field checks are reproducible with standard Node.js:

~~~sh
node check.cjs > replay.json
cmp result.json replay.json
~~~
