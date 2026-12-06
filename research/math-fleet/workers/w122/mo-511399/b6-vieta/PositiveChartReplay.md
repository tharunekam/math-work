# All origins that could retain six inputs from 23 new rational point pools

For each of 23 source curves \(y^2=(1+at)(1+bt)(1+ct)\), take the known point at zero and four listed positive integral points. Form all signed sums with total coefficient size at most eight, retaining abscissas up to negation, and include their rational two-torsion translates. On these finite source pools, **no rational change of origin and scale gives a positive integral coefficient triple retaining six distinct positive integral inputs**. This includes the four choices of a branch point to send to infinity.

The source curves are 13 four-input curves from [the common-Pell searches](../common-pell-triples), the linear B6 family at \(b=48k^2+9k\) for \(1\le |k|\le4\), the quadratic Pell specialization \(b=285855\), and the cubic-mark specialization \(b=5\). The [input file](positive-chart-sources.json) records each coefficient triple and all four ordinates. Every source identity and every generated group sum is checked by the existing [rational subgroup generator](../projective-grids/rational-origin-search.mjs).

| Count across source pools | Result |
|---|---:|
| Rational abscissas, counted once per source | 163,928 |
| Anchors surviving the necessary bounds | 282 |
| Candidate integer ratios checked | 2,422,833 |
| Anchor/scale combinations passing the square test | 96 |
| Distinct primitive charts, counted per source | 42 |
| Largest retained set among the charts examined | 4 |

## Exhaustion of the possible origins for six

Use the monic source with abscissa \(z=abc\,t\) and roots \(-ab,-ac,-bc\). Any branch-point choice for infinity is covered by this coordinate. For a finite root \(e_i\), translation by its two-torsion point acts on abscissas by
\[
 z\longmapsto e_i+\frac{(e_i-e_j)(e_i-e_k)}{z-e_i}.
\]
This is an affine change of \(1/(z-e_i)\) and permutes the branch set. The point pool is closed under those translations. Positive target inputs lie beyond all three finite roots. In the monic real source there is no point strictly below the least root. Hence only the side above the largest root can supply six retained points.

For roots \(r<s<t\), subtract \(r\) and divide by \(\gcd(s-r,t-r)\), giving roots \(0,p,q\). Let \(N/D>q\) be a source abscissa in lowest terms which becomes a positive integral target input. For the target origin \(u\), the three integers \(k=(N/D)/u,\ j=(N/D-p)/(u-p),\ l=(N/D-q)/(u-q)\) are all at least two. They satisfy
\[
 2\le k<N/(qD),\qquad
 j=\frac{k(N-pD)}{N-pDk},\qquad l=\frac{k(N-qD)}{N-qDk}.
\]
The earlier [denominator bound](../projective-grids/FixedIsogenyClass.md) gives \(q(q-p)D^2<pN\). If any chart retains six pool coordinates, at least one lies outside the five largest coordinates. Enumerating all such anchors is therefore sufficient. This argument allows rational origins outside the generated pool.

For each permissible \(k\), the code tests integrality of \(j,l\), checks that \(kjl\) is a square, and divides \((k-1,j-1,l-1)\) by its gcd to form the primitive coefficients. Every retained positive integer and ordinate is checked against the actual resulting cubic. Multiples of the primitive scale can only remove inputs. The [original affine-origin construction](../projective-grids/all-affine-origins.mjs) supplies the coordinate reconstruction.

For the \(b=285855\) source, four individual upper bounds for \(k\) exceed \(10^{13}\). Set \(m=N/\gcd(N,qD)\) and \(v=qD/\gcd(N,qD)\). Integrality of \(l=k(m-v)/(m-vk)\) implies \(m-vk\mid m(m-v)\). Enumerate the positive divisors in the permitted range and recover \(k\) exactly. The verifier checks every factor product in the [eight factorizations](positive-chart-factors.json). It verifies primality by trial division for small factors and by the Lucas \(p-1\) criterion recursively for larger ones. For each prime divisor of \(p-1\), its witness supplies the full prime-power part of \(p-1\) in the order modulo every prime divisor of \(p\). It follows that \(p\) is prime. No probable-prime assumption enters the enumeration.

The six-input problem allows additional rational points outside the radius-eight pools, as well as other source curves. The reported maximum of four concerns the charts examined for the six-point test. The discarded five largest anchors could define charts retaining up to five points.

~~~sh
node positive-chart-replay.mjs
~~~

[Reproduction source](positive-chart-replay.mjs) · [Results for all 23 inputs](positive-chart-results.json)
