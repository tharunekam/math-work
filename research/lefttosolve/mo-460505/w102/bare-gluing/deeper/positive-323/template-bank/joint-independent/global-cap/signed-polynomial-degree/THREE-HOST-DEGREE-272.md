# Three mandatory signed hosts exclude ordinary vector degree at most 272 in the first power presentation

Assume that the bare specimen 323 extends to the scoped translation design. Identify its physical ternary coordinates with the polynomial basis of $K=\mathbb F_3[T]/(T^7+T^2+2)$, encoded modulus 11. Normalize the signed displacement $F:K\to K$ at zero by $F(0)=0$. If its ordinary reduced polynomial has degree at most 272, the displacement is even, so $F(X)=G(X^2)$ with $\deg G\le136$. The origin and the 109 known projective directions give 110 distinct squared input values. Let $A$ interpolate those outputs with degree at most 109. Write $Q$ for the product of the 110 monic linear factors at their nodes. Every candidate has the form $G=A+QR$, where $\deg R\le26$.

Every extension supplies a signed native vector host on each of the distinct mandatory supports 19, 29 and 21. Their exhaustive residual domains have respectively 515, 696 and 823 rows in native archive 29404cd6ed5e1e34980068ddb9c6af26f12ac82e. A host row adds ten squared nodes beyond the original data. The three original marked support lines have disjoint projective directions, so their vector hosts are distinct. Two such hosts can have at most one common projective direction, and it must be short in both rows. This gives exactly 27, 28, 29 or 30 new distinct squared nodes.

| Additional nodes | Geometrically compatible signed triples | Interpolate with residual degree at most 26 | Also pass the signed-line identity |
| ---: | ---: | ---: | ---: |
| 27 | 6,318 | 6,318 | 0 |
| 28 | 406,211 | 202 | 0 |
| 29 | 18,856,529 | 4 | 0 |
| 30 | 196,948,469 | 0 | 0 |

The physical intersection test eliminates 78,778,593 of the 294,996,120 original row triples. For a surviving triple let $z_i$ be its $n$ additional squared nodes, $y_i=(F(d_i)-A(z_i))/Q(z_i)$, and $w_i=(\prod_{j\ne i}(z_i-z_j))^{-1}$. Its unique interpolating residual has degree at most 26 if and only if
$$
 \sum_i w_i z_i^h y_i=0\qquad (0\le h<n-27).
$$
Indeed Lagrange interpolation identifies this sum with the leading coefficient of the unique remainder of degree less than $n$ of $Z^hR(Z)$. Vanishing for successive $h$ removes the coefficients at degrees $n-1,n-2,\ldots,27$ in order. A separate program used the last 27 nodes as a basis and predicted every remaining node by direct interpolation.

On every physical signed line with points $0,d,z$, the signed displacement assigns $t=d+z$ to the three oriented differences $d,z-d,-z$. In characteristic three the latter two are $d+t$ and $d-t$. Thus $F(d+t)=F(d-t)=t$ whenever $t=F(d)$ and $d\ne0$. Among the 6,524 interpolants in the table, 6,520 fail that identity at physical input 12 and the other four fail at 13. The two independent interpolation tests agree on all counts. A separate bitset census on the original physical rows reproduces every geometric intersection count. The three-theorem Lean 4.33.1 receipt for the signed-line identity is dfe3bd833f949f728f289316429d0c29784b058a.

Ordinary vector degree is thus at least 274 in this presentation. Scaling the linear identification by any $a\in K^\times$ changes the displacement to $aF(a^{-1}X)$. Conjugation by field Frobenius changes the coefficients by the same automorphism. Both operations preserve ordinary reduced degree. The conclusion therefore also holds for the corresponding 15,302 scaled/conjugated identifications. The degree of an actual extension, and existence of any extension, remain open. Each further power presentation must pass its own complete finite census to receive the same stronger bound.

The per-field lines display the modulus, number of geometrically excluded triples, then one comma-delimited triple for each node count 27 through 30 (compatible, interpolable, signed-law survivors), followed by the first physical conflict input and its multiplicity. All C++ arithmetic uses exact finite-field operations.
