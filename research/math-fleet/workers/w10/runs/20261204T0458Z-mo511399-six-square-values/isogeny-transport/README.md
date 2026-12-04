# Two rational degree-two quotients for MO511399

No two marked abscissas in either finite pool can be positive integral inputs of the same normalized split product. The independent pass tested all four possible poles of the cubic coordinate and both orientations. This rules out the requested six on these marked sets. It leaves other rational points on the two curves and the source problem open.

| Source coefficients | Split target roots | Finite source marks | Distinct finite images | Target marks after extensions | Exterior marks in the affine chart |
|---|---|---:|---:|---:|---:|
| 1, 280, 1121 | 0, 281961, 346921 | 127 | 63 | 199 | 98 |
| 3, 10, 253 | 0, 529, 5929 | 87 | 43 | 111 | 54 |

On the first curve the four initial source inputs 0,3,6,4488 give three distinct abscissas on the quotient. The second curve has the same loss for 0,2,8,3194. Including infinity, the bounded source pools shrink from 128 to 64 and from 88 to 44 distinct images. Reversing the sign of the ordinate preserves the abscissa. Two finite image coordinates in the first case exceed the subsequent 288-bit target orbit cap. All four rational target two-torsion translates are present in the final pools.

## Exact generation

For the source with coefficients a,b,c take X=abc x and Y=abc y. Write u=X−e where e is the largest of the three roots. The shifted equation is Y²=u(u²+Au+B), with B a rational square. The degree-two map gives X′=u+A+B/u and Y′=Y(1−B/u²). Its target is Y′²=X′(X′−A+2√B)(X′−A−2√B). The program checks the curve equations on every transported abscissa.

The four source generators are the three stated positive inputs and the point with x=0. The source group ball has coefficient L1 sum at most three, negation and the four rational two-torsion translates, retaining whole orbits if a finite member lies within 240 bits. On the target the three distinct image coordinates seed a ball of radius three with orbit cap 288 bits. Separately the direct search tests X′=p/q² with 1≤q≤16, gcd(p,q)=1, and p within 8192 of a branch numerator q²e. It finds two points on the first curve and seven on the second. On the first, both direct points lie outside the transported radius-three target ball. Adjoining (277729,9018024) brings in the second and adds 76 distinct coordinates. On the second all seven direct solutions are already represented in the transported ball. Verified rational-halving tests on the direct points, the initial image points and their translates add no new halves.

## Historical point pools

For either target write the roots 0,r,s. Each odd prime dividing exactly one of r,s,s−r has a double root and a separate simple root modulo that prime, hence multiplicative reduction and conductor exponent one. The first target has odd conductor factor 105816795, exceeding the 499999 limit of the previously normalized John Cremona corpus.

The second quotient lies in the previously treated Cremona isogeny class 212520d. Its source roots multiplied by four and shifted by 4424 are exactly the cached roots of 212520d2. For an independent conductor check, replacing X by X+1 and Y by Y+X gives Tate coefficients [2,−6456,0,3123528,3129984]. In characteristic two the auxiliary cubic has a triple root zero. The subsequent quadratic has a double root zero and v₂(a₄)=3, giving III* and v₂(N)=v₂(Δ)−7=3. The odd conductor is 26565. The global reduced integral second model translates Xmin=X−2153, with the previous historical program using 4Xmin. See Cremona, Algorithms for Modular Elliptic Curves, chapter III, Algorithm 3.2, https://johncremona.github.io/book/fulltext/chapter3.pdf.

The second target has rank at least two, which suffices to meet the historical allgens rank threshold. For the split cubic, the squareclass of X−529 defines one component of full two-descent. On rational two-torsion its possible values are 1,−1,6,−6. The points with X=49 and X=169 give −30 and −10 respectively. Neither one nor their product class 3 occurs in the two-torsion image. The three nonzero rational two-torsion points have no rational halves since their branch differences include a negative value or the nonsquare 5400. Odd-order torsion maps to zero. These observations give independence modulo torsion. The report makes no assertion of the exact rank.

The initial radius-three target ball on this curve contains 87 marks. From the directly discovered points X=49 and X=169, another L1≤9 ball and their two tenfold multiples are considered only for whole translated orbits with minimum coordinate size between 241 and 288 bits in 4Xmin. This adds 24 finite marks in six orbits. Every one is beyond the earlier allgens envelope. The separately archived Cremona intpts summaries do not retain individual secant lists, so exact overlap of these 24 with that other finite screen remains unmeasured. Each of the three cached Rubinstein tables was checked row by row by its exact rational j-invariant. All 563 rows differ from both quotients.

## Integer normalization and checks

Let r₀ be the smallest branch and let W be the distance between the extreme branches in an oriented affine chart. If xᵢ=q+d hᵢ gives a positive integer input hᵢ and all aⱼ=d/(q−rⱼ) are positive integers, then q−r₀ divides xᵢ−r₀ in the rational sense of an integer quotient. Necessarily q−r₀>W. Two distinct marked inputs therefore require gcd(xᵢ−r₀,xⱼ−r₀)>W. The implementation first tests this condition in the affine chart of each two-torsion-closed pool. The independent controls transform every branch to the pole in turn, test both orientations and compare every pair by clearing a common denominator and using integer gcd. Every chart has zero qualifying edges. There are no skipped large gcd normalizations. As a positive control, the algorithm recovers (1,5,26) with inputs 1,4,24,97,17480760 when just one input is designated fresh.

Run transport.py followed by controls.py. Each compact TSV records reduced numerator, denominator and eligibility as a fresh mark. The JSON files capture all bounds, full direct point lists and exact point-set digests. The three historical source-data archives and the shared arithmetic modules are digest-bound in dependencies.sha256.
