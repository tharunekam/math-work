# Excluding arbitrary planar-function graph projections

Let \(P\) be the required marked plane of bare specimen 323. No one-dimensional quotient of \(\mathbf F_3^7\) sends \(P\) onto an affine copy of the graph of **any** planar function \(F\colon\mathbf F_3^3\to\mathbf F_3^3\). The [physical projection proof](QUADRATIC-PLANAR-PROJECTIONS.md) excludes all quadratic functions using the nine mandatory points and 109 bare signed directions. The exhaustive scalar computation here shows that every planar function on these labelled spaces has coordinate degree at most two. In particular this excludes every relative \((27,27,27,1)\) difference-set projection in the elementary abelian quotient. A 27-point Sidon set with non-subgroup missing differences is outside this conclusion.

## Scalar reduction

Write \(\delta_aF(x)=F(x+a)-F(x)\). If this map is a permutation for every nonzero \(a\), then each nonzero scalar component has nine occurrences of each of the three possible derivative values. Conversely, fix \(a\) and let \(m(y)\) count the preimages of \(y\) under the vector derivative. The scalar conditions give mass nine to each affine hyperplane. There are thirteen hyperplanes through a point \(y\), and exactly four through both \(y\) and any second point. Thus \(13\cdot9=13m(y)+4(27-m(y))\), giving \(m(y)=1\). Hence the vector functions to test correspond exactly to three-dimensional spaces of scalar functions all of whose nonzero elements have balanced derivatives. There are thirteen projective increment directions.

Subtracting an affine scalar function preserves the balance of all derivatives. Every scalar function has a unique representative vanishing at \(0,e_1,e_2,e_3\). A normalized table has 23 free trits. For archiving, one 23-bit mask marks values 1 and another marks values 2. A code is the first mask plus \(2^{23}\) times the second, stored in six little-endian bytes. The four archives contain 155,844 distinct normalized scalar tables, or 12,623,364 before affine normalization. The combined SHA-256 is `a6e0dc8834a86355a08607bc0f1ce9de5258b524d776834f8ac4b7c3a592cebb`. A. V. Sokolov previously reported the same counts of scalar ternary bent functions. [Scalar synthesis paper](https://ric.zp.edu.ua/article/view/201629) · [planar functions and relative difference sets](https://arxiv.org/abs/1401.3294).

## Two independent complete enumerations

Split the 27 values into three nine-point faces perpendicular to the last coordinate. In the faster computation an affine horizontal coordinate change and affine output normalization yield 18 representatives of the first face. The shear \((x,z)\mapsto(x+zh,z)\), followed by subtracting an output multiple of \(z\), leaves the first face fixed and gives 753 translation representatives for the second. The derivative histograms on both chosen faces prescribe the four horizontal histograms for the final face. This leaves 38,808 triples of faces, 532 of which satisfy all nine remaining increment tests. Undoing the coordinate changes and normalizing recovers 155,844 tables.

The independent computation uses **no orbit representatives**. It takes every one of the 729 normalized first faces and 6,561 normalized second faces. The four horizontal derivative histograms select candidate third faces from all 19,683 possibilities. The 4,782,969 ordered first/second face pairs leave 13,876,056 three-face candidates. Testing the other nine directions returns exactly the same 155,844 tables once each. Nine disjoint first-face intervals have independent count and digest receipts in the [aggregate certificate](all-planar-projection-obstruction.json). [First enumeration](enumerate-normalized-planar-components.mjs) · [direct enumeration](independently-exhaust-planar-components.mjs).

## Which scalar functions occur in a three-dimensional space

Affine changes in input, scalar negation and renormalization partition the tables into six classes. For each representative \(f\) take all \(g\) for which \(g,f+g,f-g\) are present. The nonzero projective classes modulo \(\langle f\rangle\) each contain six such tables. A projective line spanned by two quotient classes \(g,h\) can belong to the desired space precisely when both \(g+h\) and \(g-h\) also belong to the allowed list. Every complete line was recovered from all six unordered pairs of its four projective points.

| Representative code | Class size | Degree at most two | Allowed projective points modulo the representative | Complete lines |
|---:|---:|:---:|---:|---:|
| 1738191920 | 16,848 | No | 0 | 0 |
| 1741059120 | 101,088 | No | 0 | 0 |
| 1865980449 | 16,848 | No | 18 | 0 |
| 3996162595 | 3,744 | No | 26 | 0 |
| 7094005938 | 16,848 | No | 0 | 0 |
| 7327167510 | 468 | Yes | 104 | 16 |

The five nonquadratic scalar classes contribute no plane of components. The quadratic class has 468 members, each occurring in 16 three-dimensional component spaces. Counting their 26 nonzero elements gives \(468\cdot16/26=288\) spaces. The separate enumeration of all 33,880 nets of symmetric forms returned exactly these 288 possibilities. They split into the square and fourth-power classes addressed by the physical projection proof. Choosing an ordered component basis and restoring the three arbitrary affine outputs gives \(288\cdot 11{,}232\cdot81^3=1{,}719{,}113{,}849{,}856\) labelled planar functions. [Full component search](classify-planar-component-spaces.mjs) · [explicit component spaces](all-ternary-planar-component-spaces.json).

To regenerate the scalar archive use `node enumerate-normalized-planar-components.mjs PREFIX`; it writes `PREFIX.bin` and the census metadata. The independent direct command is `node independently-exhaust-planar-components.mjs FIRST END PREFIX.bin OUTPUT`. Every interval is half-open. Use `node classify-planar-component-spaces.mjs PREFIX.bin OUTPUT` for the six scalar classes and all component spaces. The included numerical certificates have independent finite replays. The full projection exclusion currently has no Lean kernel receipt. The general hyperplane incidence implication was separately submitted to the pinned [Lean checker](https://github.com/tharunekam/math-work/actions/runs/47578274577).
