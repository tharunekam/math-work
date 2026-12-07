# All positive integral charts in two rational isogeny classes of rank eight

Each rational isogeny class contains exactly one primitive positive coefficient model with an integral positive marked input. Its two positive inputs are 1 and 4. In particular neither class supplies a six-input model.

The eight generators in each of the two earlier rank-eight certificates generate the full free Mordell–Weil group. The torsion group is \((\mathbb Z/2)^2\) in each case. The certificate uses a unimodularly reduced basis for the effective-height calculations.

| Positive coefficient model | Minimum canonical height | Strict subgroup-index bound | Independent odd-prime reduction characters | Gram eigenvalue lower bound |
|---|---:|---:|---:|---:|
| \(2596,20351,374999\) | \(>18/8\) | \(<47\) | 112 | \(1054243/2000000\) |
| \(155681,803735,878042\) | \(>14/8\) | \(<163\) | 296 | \(560557/2000000\) |

The earlier certificate proves rank eight by matching the local two-Selmer upper bound with ten independent global Kummer classes, including two rational two-torsion generators. This also proves an odd subgroup index. The present verifier checks the eight-by-eight integral basis changes by exact determinants and rational affine addition. [Rank-eight certificate](../two-rank-eight-models/README.md)

Good-reduction orders have gcd four. The verifier reconstructs Frobenius obstructions for every possible rational odd-prime isogeny degree. Each immediate two-isogenous neighbor has only the dual rational two-isogeny, since \(pq\) and \(q(q-p)\) are nonsquares and \(p(p-q)<0\). Odd-degree Galois representations are preserved by two-isogeny. Each displayed split model is therefore the unique rational full-two-torsion vertex in its rational isogeny class.

## Minimum heights from factor pairs

Write \(E\colon Y^2=Z(Z-p)(Z-q)\). For a nontorsion point \(P\), let \(Z(2P)=N/D^2\) in lowest terms. The three coordinates
\[
a^2=N,\qquad b^2=N-pD^2,\qquad c^2=N-qD^2
\]
are positive integral squares. The duplication estimate gives
\[
N^3\le e^{24\widehat h(P)}K\frac{q^2}{(q-p)^2}.
\]
The verifier computes \(K\) from the root differences, including the local nonresidue exclusions for doubles already proved in the nineteen-class packet. [Local duplication and canonical-height bounds](../nineteen-four-input-classes/README.md)

At a trial height \(j/8\), take the certified upper bound
\[
N_{\max}^3\le 2^{\lceil3000j/693\rceil}K\frac{q^2}{(q-p)^2}
\]
with \(N_{\max}\) the integer cube-root floor. Then \(D\le\lfloor\sqrt{N_{\max}/q}\rfloor\). For each such \(D\), factor
\[
(b-c)(b+c)=(q-p)D^2.
\]
Every positive solution gives \(u=b-c,\ v=b+c\), with \(u\le v\), \(uv=(q-p)D^2\) and \(u\equiv v\bmod2\). Conversely every such factor pair determines \(b,c\). The verifier checks \(N=qD^2+c^2\le N_{\max}\), whether \(N=a^2\), and \(\gcd(a,D)=1\). Thus it enumerates all possible doubles below the trial height.

| Model | \(K\) | \(N_{\max}\) | \(D_{\max}\) | Factor pairs | Possible double \(Z\) | Certified lower height of that double |
|---|---:|---:|---:|---:|---:|---:|
| \(2596,20351,374999\) | 82538991616 | 1191234935508 | 12 | 2688 | 38563926129 | \(9315788/10^6\) |
| \(155681,803735,878042\) | 1216813692389923450944 | 191904795954477 | 18 | 2976 | 582242250304 | \(7767166/10^6\) |

There is exactly one possible double in each enumeration. Six exact doublings with directed logarithm bounds prove that each has canonical height strictly greater than four times the trial height. These calculations establish the two minimum-height bounds in the first table.

## Lattice index and odd saturation

For a Mordell–Weil lattice with minimum squared length greater than \(\mu\), set
\[
w(x)=\max(1-2\|x\|^2/\mu,0).
\]
The sum of the translates of \(w\) over the lattice is at most one. Indeed, if \(k\) lattice translates at a point have positive weight, their displacement vectors \(v_i\) satisfy
\[
k\sum_i\|v_i\|^2-\left\|\sum_i v_i\right\|^2
=\sum_{i<j}\|v_i-v_j\|^2\ge\frac{k(k-1)}2\mu.
\]
Hence \(\sum_i\|v_i\|^2\ge(k-1)\mu/2\), giving the asserted bound. Integrating over a fundamental region yields
\[
\operatorname{covol}(\Lambda)\ge\int_{\mathbb R^8}w(x)\,dx
=\frac{\pi^4\mu^4}{1920}.
\]
This elementary Blichfeldt bound applies to the full rank-eight lattice.

Six exact doublings enclose every pairing in the Gram matrix of the known subgroup. Its two determinant upper bounds are below 3705.744 and 5918.491. Dividing their square roots by the full-lattice covolume lower bounds gives the strict index bounds in the table. The verifier performs the comparisons with integers and \(\pi>3.14\).

For every odd prime through each bound, eight independent finite-field reduction characters exclude divisibility of the subgroup index by that prime. An independent finite-field implementation checks point counts, projected generator points, discrete logarithms in the cyclic prime-order subgroups and matrix ranks. Together with the earlier two-descent calculation, this proves full saturation.

## Initial bound for elliptic logarithms

Let \(M\) be the largest absolute free-basis coefficient. Double the point to remove its rational two-torsion component. A nonzero free word remains nontorsion, so its elliptic logarithm \(L\), reduced by an integral real period, is nonzero. The inherited archimedean and duplication estimates give
\[
N<Z^2,\quad \widehat h(P)<\log Z+C_+/6,\quad Z\le q+16/|L|^2.
\]
Here \(Z=N/d\) is the eligible group abscissa in lowest terms, with \(d\) its entire square denominator. Eligibility forces \(Z>2q\) and \(q(q-p)d^2<pN\). The height pairing gives \(\widehat h(P)\ge\lambda M^2\). The two verified caps on \(C_+\) are 135 and 161. Both eigenvalue lower bounds exceed \(10^{-3}\), and both largest roots are below \(10^{12}\).

Use the corrected explicit David constant in Stroeker and Tzanakis, Appendix, p. 18. For \(r=8\), \(\mathcal E=e\) and \(A_i=1000\) for all nine factors,
\[
c_4=
2.9\,10^{6r+12}4^{2(r+1)^2}(r+2)^{2r^2+13r+23.3}
(\log\mathcal E)^{-2r-3}\prod_i A_i
<3\cdot10^{60}4^{162}10^{256}1000^9<10^{442}.
\]
The short-model height and \(j\)-height are below 200. The doubled-generator heights are below 19 in both classes. The period-area terms are at most \(3\pi\sqrt{q/(q-p)}\), below 28 and 67 respectively. These bounds permit every stated \(A_i\). [Explicit estimate in the corrected paper](https://users.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf#page=18)

Suppose \(M\ge10^{350}\) and put \(t=\log M\). Let \(B=\lceil e^{1000}\rceil(10M+10)\). Then \(t\ge700\), \(\log B+1<3t\) and \(\log\log B+1+h_E<t\). Substitution gives \(-\log|L|<3\cdot10^{442}t^{11}\), whence \(M^2<10^{447}t^{11}\). At \(M=10^{350}\), \(t<807\), and the right-hand side is below \(10^{480}\). The ratio \(e^{2t}/t^{11}\) increases for \(t>11/2\). This contradiction proves \(M<10^{350}\).

## Directed periods and finite lattice reductions

The verifier bounds the real period and each doubled-generator elliptic logarithm using Carlson duplication at 3,330 decimal digits. The three lattice reductions use scales with 3,195, 49 and 29 decimal digits. Exact integer lattice transformations and exact lower bounds for Gram–Schmidt lengths certify the successive caps. A direct nearest-residue enumeration on the circle of order \(2^{62}\) then improves those caps. Splitting the eight-dimensional coefficient box into two four-dimensional boxes permits a complete exact comparison.

| Model | Three lattice caps | Finite input cap | Computed minima | Lower bounds after rounding | Final cap |
|---|---|---|---|---|---:|
| \(2596,20351,374999\) | 158, 21, 17 | 17, 13 | 782219, 6227642 | 782083, 6227538 | 13 |
| \(155681,803735,878042\) | 216, 30, 25 | 25, 20 | 52093, 350945 | 51893, 350785 | 20 |

The largest half-box contains \(51^4=6{,}765{,}201\) residues. A second implementation sorts both half-boxes and merges their circle positions. It reproduces each minimum and checks the supplied minimizing vector. For the terminal search, the directed Gram and period filters exclude words whose heights or logarithms cannot satisfy the necessary origin bound. Periods below the resolution of the last available pruning bin receive an exact group evaluation. Every retained word is combined with all four rational two-torsion points. [Terminal chart search and origin criterion](../eleven-five-mark-classes/README.md)

## Every rational origin

For each eligible normalized abscissa \(n/d\), the positive first ratio \(j=1+ax\) satisfies \(j\ge2\), \(q d j<n\), and \(n-p d j\) divides \(n(n-pd)\). The corresponding second and third ratios must be the integers
\[
j(n-pd)/(n-pdj),\qquad j(n-qd)/(n-qdj).
\]
Their product with \(j\) must be a square. The common gcd of the three ratios minus one recovers the input \(x\) for the primitive coefficient triple. The certificate supplies complete factorizations and recursive primality proofs for every denominator divisor search. The alternative check uses affine addition, recursive divisor enumeration and direct substitution of all resulting marks.

| Model | Group words evaluated exactly | Eligible coordinates | Divisors checked | Origin | All positive \((x,y)\) |
|---|---:|---:|---:|---|---|
| \(2596,20351,374999\) | 334493 | 109 | 4615182 | \(7631604649\) | \((1,4452000),(4,35610165)\) |
| \(155681,803735,878042\) | 582740 | 139 | 54122874 | \(705713086870\) | \((1,331462044),(4,2651687595)\) |

Both curves have distinct rational \(j\)-invariants. Since each has a unique full rational two-torsion vertex, their isogeny classes are distinct. Their rank also distinguishes them from the previous 22 classes of rank at most five. The combined three packets cover **24 rational isogeny classes, 44 primitive positive models, and 112 distinct model/input pairs**. [Nineteen classes and the three earlier classes](../nineteen-four-input-classes/README.md)

## Reproduction

Run the three checks in this directory. The original rank proof is in the adjacent two-rank-eight-models directory.

~~~sh
node verify-group.mjs
node verify-charts.mjs
node verify-charts-independent.mjs
~~~

The three program bodies were exercised in cloud V8. The native Node file-loading entrypoints await a native runtime.
