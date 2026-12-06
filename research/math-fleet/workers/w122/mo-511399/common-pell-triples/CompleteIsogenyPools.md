# Integral points carried across every rational cyclic isogeny in the Cremona tables

The 50 conductor ranges contain 3,064,705 elliptic-curve records and 101,772 split curves. For each split target, carry over the listed integral abscissas of **every** curve in its rational isogeny class along the primitive rational isogeny. Include the native points, one doubling, both signed pair sums and all rational two-torsion translates. Across the 45,241 targets which gain a coordinate, there are 1,488,513 distinct resulting finite abscissas. No choice of rational origin and positive scaling retains six as positive integral inputs on one positive integral coefficient triple. The only five are the known marks on \((1,5,26)\). The [native census](../cremona-origins/CremonaOriginCensus.md) covers all targets whose pool stayed unchanged.

| Cyclic degree | Ordered source and split target pairs | Finite images of listed source abscissas |
|---:|---:|---:|
| 1 | 101,772 | All listed native abscissas |
| 2 | 305,316 | 294,061 |
| 3 | 1,212 | 4,583 |
| 4 | 28,200 | 19,244 |
| 6 | 3,636 | 2,368 |
| 8 | 2,316 | 983 |

Each nonidentity source–target pair is checked against the published minimal-degree isogeny matrix, including both directions when both curves split. The basis of rational homomorphisms between two rationally isogenous curves is unique up to sign among those with cyclic kernel. Indeed the rational endomorphism algebra of any elliptic curve over the rationals is the rationals, including imaginary quadratic CM over the algebraic closure. Any common integer factor in a generator would put the full multiplied torsion subgroup in its kernel. Negation does not change the abscissa.

For the unrestricted degrees, let a split curve have a rational cyclic subgroup of order \(m\). Precompose its quotient with the dual of a quotient by a rational order-two subgroup distinct from the two-part kernel line, if present. The resulting \(2m\)-isogeny is cyclic because its kernel cannot contain full two-torsion. For odd \(m\), the \(m\)-quotient still has full rational two-torsion and one can also postcompose at a different order-two line, giving a cyclic \(4m\)-isogeny. The rational cyclic isogeny degree list of Mazur and Kenku leaves only \(m=1,2,3,4,6,8\). In particular a degree-six map from a nonsplit curve to a split target factors first by two and then by three between split curves. [Mazur–Kenku degree theorem, as stated by Daniels and González-Jiménez](https://verso.mat.uam.es/~enrique.gonzalez.jimenez/research/tables/tors6/28_Daniels_Gonzalez-Jimenez-Torsion_Over_Sextic_Fields.pdf#page=4)

## Exact maps and origin tests

Use \(X=4x,\ Y=8y+4a_1x+4a_3\), giving an integral monic \(Y^2=f(X)=X^3+AX^2+BX+C\). At a rational root \(e\), set \(z=X-e,\ L=3e+A,\ H=f'(e)\). The two-isogeny sends \(z\) to \(w=z+L+H/z\) on \(Y'^2=w((w-L)^2-4H)\). At a three-kernel abscissa \(t\), use \(z=X-t,\ u=3t+A,\ v=f'(t),\ k=f(t)\). The map sends \(z\) to \(z+2v/z+4k/z^2\) on the cubic \(w^3+uw^2-9vw-27k-8uv\). The three-division quartic in \(s=3t\) is monic and its critical points are the three branch roots multiplied by three. Exact integer bisection gives every rational three-torsion kernel on the split models. All edge transports to the published minimal model are checked by cubic coefficient identities. A minimal-degree path with the required product was found for every matrix entry ending at a split curve. Each resulting finite coordinate is verified to have a rational ordinate on the target. [Vélu identities and previous Lean verification](../split-isogenies/SplitNeighbors.md)

Across the changed targets the common-origin gcd tests leave 42,220 individually eligible coordinates, 1,129 compatible pairs, 87 triples, 10 subsets of four and one subset of five. Explicit square roots on the sole five chart are \(18,105,1375,10962,833320674911\). These finite pools are distinct from the complete rational group computation on [the exceptional isogeny class](AllOrigins21840f.md).

A separate run used all 217,442 nonsplit sources with a listed abscissa and split immediate two-isogenous target. This includes 212,961 sources below the earlier eight-coordinate threshold. It checked 249,259 finite forward images and 216,832 inverse points under the dual map. The latter have \(w=2z+L\pm2\sqrt{z^2+Lz+H}\), with \(Y'=\pm2w\sqrt z\) when the source ordinate is nonzero. Every such inverse coordinate was already a listed integral point on the minimal split target. The 40,476 enlarged models give 1,365,044 coordinates after the signed pair and torsion operations, again with the same single five chart. [Earlier rich-source transfer](../nonsplit-source-isogenies/README.md)

Run the verifier with a checkout of ecdata at commit 6fedd3ab463a70e52061ebc0b04832ad19fd2e01. It checks all 50 integral-point and all 50 isogeny-matrix Git blob digests, reproduces both runs, and compares every per-range count. [Cremona integral data](https://github.com/JohnCremona/ecdata/tree/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/intpts) · [Cremona isogeny matrices](https://github.com/JohnCremona/ecdata/tree/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allisog)

~~~sh
node verify-complete-isogeny-pools.mjs path/to/ecdata
~~~
