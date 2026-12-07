# Three complete four-input rational isogeny classes

Exactly six primitive triples in the three rational isogeny classes below admit a positive integer input for
\[
(1+ax)(1+bx)(1+cx)=y^2,\qquad 0<a<b<c.
\]
The table gives every positive integer input for every primitive model in those classes.

| Source class | Primitive triple | Every positive input |
|---|---|---|
| \((3,29,237629)\) | \((3,29,237629)\) | \(1,11,2731,316075\) |
| \((5,12,1247)\) | \((5,12,1247)\) | \(1,11,24,7060\) |
| \((5,12,1247)\) | \((95,207,1247)\) | \(1\) |
| \((5,12,1247)\) | \((95,138,203)\) | \(16\) |
| \((8,17,198449)\) | \((8,17,198449)\) | \(1,3,172,1459\) |
| \((8,17,198449)\) | \((11024,22049,198449)\) | \(1\) |

The three source models each have exactly four inputs. The three companion models each have exactly one. All fifteen input/ordinate pairs are stored in the certificate and pass direct integer multiplication. A nonprimitive triple \(g(a,b,c)\) has precisely the inputs \(n/g\) for the listed inputs \(n\) divisible by \(g\).

The new coefficient census discovered \((8,17,198449)\) with ordinates \(5670,27820,11725155,289537092\) at \(1,3,172,1459\). It is absent from the pinned 457-model corpus, the earlier 662-coefficient transpose reservoir and the newer transpose pools checked during this search. The fixed-model lists for all three source curves also have separate generalized-Pell certificates. [Pinned source corpus](../../pell-secant-orbits/source-models.json) · [Earlier transpose reservoir](../../transposed-inputs/README.md) · [Earlier two fixed models](../two-four-input-fibers/) · [New fixed model](../two-four-input-fibers/EightSeventeenFiber.md)

## Rational groups and isogenies

Put \(Z=bc(1+ax)\) and \(Y=abc\,y\). The resulting equation is
\[
Y^2=Z\bigl(Z-c(b-a)\bigr)\bigl(Z-b(c-a)\bigr).
\]
For the third source divide \(Z,Y\) by \(3^2,3^3\). The other sources use scale one.

| Source | \(p\) | \(q\) | Rank | Proven minimum canonical height | Index bound | Final word cap |
|---|---:|---:|---:|---:|---:|---:|
| \(3,29,237629\) | 6178354 | 6891154 | 4 | \(>1\) | \(<11\) | 8 |
| \(5,12,1247\) | 8729 | 14904 | 4 | \(>5/8\) | \(<9\) | 8 |
| \(8,17,198449\) | 198449 | 374833 | 4 | \(>3/4\) | \(<36\) | 7 |

Each two-Selmer computation gives rank at most four. The stored four generators together with two independent rational two-torsion points have 64 distinct global Kummer classes. This proves rank four and an odd subgroup index. The full local images have order eight at two and order four at every odd bad prime. Both verifiers reconstruct the local witnesses and the global square classes.

Good-reduction point counts give torsion exactly \((\mathbb Z/2)^2\). The largest root \(q\) is a nonsquare on every model. The other nonzero two-torsion points have a negative root difference, so no nonzero rational two-torsion point has a rational half. This also supplies the zero-parity check for the direct halving certificates.

For every possible odd prime degree \(3,5,7,11,13,17,19,37,43,67,163\), a good Frobenius polynomial has nonsquare discriminant modulo that degree. Thus there is no rational odd-prime isogeny. Moreover \(pq\) and \(q(q-p)\) are nonsquares and \(p(p-q)<0\). Each immediate two-isogenous neighbor has only its dual rational two-isogeny. Odd-degree representations are preserved by two-isogeny. Consequently the displayed split curve is the unique full-split vertex in its rational isogeny class. The three rational \(j\)-invariants are distinct.

## Minimum heights and full saturation

The certificate uses the unchanged exact height and saturation modules from the completed eleven-class proof. Its dependency commit is `b635b33a9407b60f3e9d307af48d53dc3244bdab`. The canonical height convention is
\[
\widehat h(P)=\lim_{m\to\infty}\frac{h(x(2^mP))}{2\cdot4^m}.
\]
Six exact doublings and directed logarithm bounds enclose every Gram entry. The certified lower eigenvalue bounds are \(1569076/2000000\), \(1135853/2000000\) and \(1689089/2000000\). [Reusable group proof and sources](../eleven-five-mark-classes/README.md)

For a nontorsion point \(P\), write \(x(2P)=N/d^2\) in lowest terms. Then \(N>qd^2\), and \(N,N-pd^2,N-qd^2\) are all squares. The duplication estimate gives
\[
N^3\le \exp(24\widehat h(P))\,K\,\frac{q^2}{(q-p)^2}.
\]
The local duplication constants \(K\) are \(47518419363840000\), \(1049760000\) and \(21894529024\). The first curve has the shared two-adic gap valuations \(1,1,5\), covered by the existing unequal-depth cluster argument. The third curve's scale-three change removes the common odd square before this bound is applied.

At the trial heights in the table, the complete triple-of-squares enumerations inspect 981451, 952 and 904 pairs. The first two enumerations produce two possible doubles each. Their separately certified canonical heights exceed four times the corresponding trial height. The third enumeration has no possible double. These computations prove the stated minimum heights.

Disjoint radius-\(\sqrt{\mu}/2\) balls in the rank-four Mordell–Weil lattice, together with the Gram determinant upper bounds, give the strict index bounds in the table. The comparisons use only integers and \(\pi>3.14\). At every odd prime through 11, 9 and 36, respectively, independent finite-field reduction characters have rank four. This eliminates every possible odd index. The two-descent calculation eliminates an even index, proving that each stored basis generates the full free group.

## All heights and all rational chart origins

All three curves satisfy the existing effective-logarithm hypotheses. Their ranks are at most six, their largest roots are below \(2.3\cdot10^8\), all doubled generator heights are below 35, and
\[
3\pi\sqrt{\frac q{q-p}}<40.
\]
The same explicit David bound therefore gives an initial coefficient bound \(M<10^{350}\). Directed Carlson integrals, unimodular lattice reductions and exhaustive finite period-distance searches reduce it to the word caps in the table. The independent verifier checks every lattice determinant and exhausts the four-dimensional finite period-distance boxes. [Effective logarithm argument](../eleven-five-mark-classes/README.md)

For a possible positive marked point, let \(Z=N/D\) be its reduced coordinate and put \(j=1+ax\). The necessary inequalities are
\[
N>2qD,\qquad pN>q(q-p)D^2.
\]
The exact group enumeration includes every word satisfying the height and period bounds and all four rational two-torsion translates.

| Source | Exactly evaluated words | Eligible coordinates | Divisors inspected |
|---|---:|---:|---:|
| \(3,29,237629\) | 993 | 22 | 456609 |
| \(5,12,1247\) | 1450 | 45 | 87105 |
| \(8,17,198449\) | 367 | 14 | 39591 |

For every eligible coordinate, every positive integral chart origin is reconstructed from
\[
i_2=\frac{j(N-pD)}{N-pDj},\qquad
i_3=\frac{j(N-qD)}{N-qDj}.
\]
Integrality implies \(N-pDj\mid N(N-pD)\). Both verifiers enumerate every divisor, require \(j\ge2\) and \(jqD<N\), and test integrality and the square condition \(ji_2i_3=y^2\). Then
\[
x=\gcd(j-1,i_2-1,i_3-1),\qquad
(a,b,c)=\frac{(j-1,i_2-1,i_3-1)}x.
\]
The corresponding rational chart origin is \(H=N/(jD)\). The ratio of the cubic values at \(Z\) and \(H\) is \(ji_2i_3\), so the recovered origin belongs to the same rational curve.

The divisor enumeration yields exactly four, six and five marked pairs in the three classes. Independent affine group operations reproduce all 81 eligible coordinates. Complete factorizations and recursive Lucas prime certificates make the divisor coverage independently checkable. [General origin argument](../EffectiveAllRationalCharts.md)

## Replay

Run both entry points from this directory.

```sh
node verify.mjs
node verify-independent.mjs
```

The primary entry point reuses the existing two-descent, height, saturation, logarithm, group-enumeration and origin modules without mathematical changes. The independent entry point reconstructs the local images, reduction characters, lattice certificates, finite period minima, affine point operations, primality proofs and divisor enumeration.

Both verifier bodies passed in cloud V8. The native runtime was offline during this packet, so the Node file-loading entry points await a native replay. The exact coefficient census also ran entirely in V8, replacing the interrupted native job.
