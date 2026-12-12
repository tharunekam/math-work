# Affine-field rigidity of small palettes and ramified quadratic rectangles

Research only; no root acceptance. Run lts-w32-20261212t202100z-quadratic-field-rigidity started from 1b4faedd5a6e63458272d250801ebce81a71567e. Generation 152 has live foreground lease through 2026-12-12T21:31:09Z, so this is a disjoint construction subtask; do not modify aggregate checker, STATE, CLAIM or registries. Exact target statement and current ownership read, latest foreground primitive-direction energy work read. This packet explores a different quadratic metric rather than another integer-pin denominator class.

## 1. Affine-field rigidity theorem

Let A,B be finite disjoint nonempty subsets of the Euclidean plane, K their actual number of squared cross-distance labels, with |A|>4K and |B|>2K. Let F be any subfield of R. Assume all squared cross-distance labels lie in one affine coset c+F, i.e. all their pairwise differences belong to F. Then:

* the actual labels themselves belong to F (so c belongs to F);
* there is a common affine coordinate system in which every point of A and B has coordinates in F^2, and the squared Euclidean metric is a positive definite 2-by-2 symmetric matrix G over F;
* G, all coordinates and the relative origin are recoverable over F from differences of cross-distance entries alone, up to the choice of independent anchor pairs.

Proof. A is not contained in the zero set of any nonzero real polynomial P of degree <=2. For any b in B, pigeonhole gives a circle centered at b containing at least five distinct points of A. Its radius is positive by disjointness. The restriction of P to this circle, parameterized by cos(theta),sin(theta), is a trigonometric polynomial of degree at most 2. On multiplying by exp(2 i theta), it becomes an ordinary complex polynomial of degree at most 4 in exp(i theta). Five distinct circle points force it to vanish identically. Comparing the constant, first and second angular harmonics shows that P is a nonzero scalar multiple of this circle's equation: the quadratic part is a scalar multiple of x^2+y^2, the linear part fixes its center, and the constant fixes its radius. In particular P cannot vanish on two circles with distinct centers. Apply the same pigeonhole argument to a second distinct b, contradiction. This argument includes degenerate conics, lines and constant polynomials. B cannot be collinear because every circle at any opposite pin meets a line in at most two points, giving |B|<=2K. Thus both colors span the plane affinely.

Choose a0,b0 and independent difference bases U=(a1-a0,a2-a0), V=(b1-b0,b2-b0) as matrices with two columns; write t=a0-b0, u=a-a0=Ux, v=b-b0=Vy. Denote D(a,b)=|a-b|^2. The cross difference

  D(a,b)-D(a,b0)-D(a0,b)+D(a0,b0) = -2 u dot v

belongs to F, since the common affine offset cancels. Thus M=U^T V is in F^{2x2} and invertible, and M^T x and M y are in F^2 by using opposite anchors. Hence x,y are in F^2. Put G=U^T U, h=U^T t. For every a,

  D(a,b0)-D(a0,b0)=x^T G x+2h^T x in F.

The rows (x1^2,2x1x2,x2^2,2x1,2x2) span R^5: otherwise a nonzero real quadratic without constant vanishes on the A-coordinate set, hence after the invertible affine coordinate change on A itself, contradiction. Choose five independent rows, invert their F-valued matrix, and solve for (G11,G12,G22,h1,h2) over F. Then U^{-1}t=G^{-1}h and U^{-1}V=G^{-1}M belong to F. In particular relative to a0 all coordinates are in F^2. Finally D(a0,b0)=h^T G^{-1}h in F; each label belongs to F, proving the affine-offset claim. No assumption on the degree of F, algebraicity or integrality is needed.

Corollary (no nonzero global additive shift). If another planar realization of the same indexed complete distance table has squared labels D'=lambda D+mu, lambda !=0, then lambda>0 and mu=0, under the same cardinality hypotheses. Even if the second realization were initially degenerate, the cross-dot anchor matrix is lambda M and invertible, so the second color bases are independent. The reconstructed x,y are unchanged by lambda; the five independent equations give G'=lambda G and h'=lambda h. Positive definiteness forces lambda>0 and D'(a0,b0)=h'^T (G')^{-1} h'=lambda D(a0,b0), forcing mu=0. The common coordinates then agree, giving a similarity. This obstruction addresses palette affine compression, not an arbitrary nonlinear relabeling.

Corollary (squareclass test). If F=Q, the configuration after a similarity lies in the integer Cartesian lattice iff det G is a square in Q. For sufficiency use a=G11>0,b=G12,c=G22 and Q_G/a=(x+(b/a)y)^2+(det G/a^2)y^2, then clear rational coordinate denominators. For necessity a similarity to rational Cartesian coordinates has squared scale s in Q (ratio of any nonzero squared label), and the two anchor vectors then give rational Cartesian columns U' with (det U')^2=det(sG)=s^2 det G. Thus det G is square. General rational-coordinate metric forms are not automatically Gaussian-coordinate forms.

Example that the nonsquare alternative really occurs even with K<n/4: take the disjoint even-even and odd-odd full M-by-M rectangles in metric x^2+3y^2, n=M^2. Every squared label is a represented integer <=16 M^2. At an odd prime p=2 mod 3, if p divides x^2+3y^2 then both coordinates are divisible by p (quadratic reciprocity, -3 is a nonsquare), so the p-adic valuation is even. For any fixed finite set of such primes, labels cannot have valuation exactly one. CRT modulo product p^2 bounds the upper density by product(1-(p-1)/p^2). The sum of reciprocals of primes 2 mod 3 diverges, hence this upper density can be made arbitrarily small; represented labels are o(M^2). Eventually K<n/4. But the anchor Gram diag(4,12) has determinant 48, not a rational square. This argument establishes only o(n), not the target o(n/sqrt(log n)); the ordinary fixed-discriminant lattice asymptotics are well known (Moree--Osburn, Two-dimensional lattices with few distances, https://maths.ucd.ie/~osburn/lattices.pdf). No claim that this example improves the classical grid.

## 2. Actual ramified rectangle construction and factor budget

Let d be an odd positive squarefree product of distinct primes 1 mod 4. These are Gaussian-split primes but ramified in the *different* imaginary quadratic norm x^2+d y^2. Let A={(2x,2y sqrt(d)):0<=x<M,0<=y<H}, B={(2x+1,(2y+1)sqrt(d)):same ranges}. They are disjoint balanced with n=MH. The complete attained squared palette is exactly

  S={ (2i-1)^2+d(2j-1)^2 : 1<=i<=M,1<=j<=H }.

Every pair is in this alphabet, and every entry is attained because each odd absolute difference independently occurs. gcd(S)=2 for M>=2 since d=1 mod 4, S contains 1+d and 9+d and their gcd is 2, and every label even. After scaling all physical coordinates by 1/sqrt(2), the integral spectrum has gcd 1. Coordinates are generally not rational Cartesian; comparisons to d are arithmetic height comparisons, NOT claims about an actual Gaussian CRT period.

Within one j layer the M labels are distinct. For j<k, equal labels imply x>x'>0 odd and u=(x-x')/2,v=(x+x')/2 satisfy

  0<u<v, u v=d(k-j)(k+j-1), u+v<=2M-1, u+v odd.

Conversely each such divisor pair realizes exactly one actual equality between these two layers, via x=u+v,x'=v-u. Thus exact cross-layer collision-pair count is the sum of eligible divisor pairs. This counts pairs of distinct alphabet entries, not all geometric edge multiplicities. With arbitrary multiplicity f at a label, losing f-1 alphabet entries is at most choose(f,2). Consequently

  K >= MH - sum_{j<k} tau(d(k-j)(k+j-1))
    >= MH - 4 tau(d) H^2 (1+ln(2H))^2.

Indeed tau(ab)<=tau(a)tau(b), the map (j,k)->(k-j,k+j-1) is injective into [1,2H]^2, and sum_{m<=2H}tau(m)<=2H(1+ln(2H)) by the harmonic sum. For arbitrary balanced masks of size n in the same two parity rectangles, fix any pin: at most four opposite points give the same absolute displacement pair; the distinct alphabet entries are >=n/4, and the same global collision-pair cap bounds losses. Thus K>=n/4-4 tau(d)H^2(1+ln(2H))^2. Also K>=n/4H for any mask since a fixed label has at most H positive absolute ordinate choices and at most four sign choices. For full rectangles the latter improves to K>=M. These bounds rule out fixed H or growing H with tau(d) H^2 log^2(H)=o(n), but do not cover all shapes.

## 3. Growing, simultaneous attained collisions, not just support overlaps

Write d=P Q d0 with P,Q distinct primes 1 mod 4, d0 a squarefree product of r other such primes. For each e|d0 and j=1,...,H-1, put u=P e (odd), v=2Q j d0/e (even). Then uv=2dj, and the actual adjacent-layer identity is

  (u+v)^2+d(2j-1)^2=(u-v)^2+d(2j+1)^2.

Choose 2M-1>=P d0+2Q(H-1)d0 (a sufficient but not minimal cutoff). Then both odd absolute abscissae lie in the alphabet. Each of the 2^r choices gives a distinct pair for each j: odd/even parity identifies u and v uniquely from the unordered factor pair, and u determines e. In a given adjacent layer pair, the collision edges form a matching since labels are injective within each layer. Their union over all adjacent layers is a forest: any hypothetical cycle has a vertex in a minimal layer on the cycle with two distinct neighbors one layer above, violating matching. Every connected component has one equal label, so these edges alone give at least (H-1)2^r independent losses:

  K <= MH-(H-1)2^r.

More collisions may occur; no equality with this upper bound is asserted. Each designated alphabet equality is between actual complete mixed distances. Choose d0 with growing sum log(p)/p (divergence for primes 1 mod 4), choose P much larger than H and tau(d0)H log^2 H, and Q much larger than P, distinct from d0, with M minimally satisfying the cutoff. Then normalized squared physical radius about origin divided by d^2 is at most

  [(P d0+2Q(H-1)d0+2)^2 + d(2H-1)^2]/(2d^2),

which tends to zero as P/H and Q grow. Widely separated prime blocks and unbounded numbers of actual adjacent-layer collisions are possible even for H growing. Nevertheless for these large P,Q the divisor lower bound gives K=(1-o(1))n, not root-scale compression. This is a negative answer to the specific attempt to change quadratic squareclass and exploit large ramified products. No Gaussian subperiod or effective CRT-period claim; d is a form parameter.

## 4. Verification and review

ramified-rectangles.js lists every mixed edge for ten half-shift constructions, ten same-shape axial controls and ten ordinary square-grid controls with equal cardinalities, 9,044,127 total. It asserts exact alphabet equality, exact factor-pair count, and the forest inequality. ramified-replay.js independently computes complete palettes by weighted displacement convolution, including truncated square controls, and counts collisions by integer-square-root tests rather than divisors. All 110 compared checks agree and the summed weights account for 9,044,127 mixed edges. Six of ten constructions improve against the axial control, none beats the ordinary square grid. Best observed n=480, d=1105, K=461 vs axial 476 and ordinary square 198. Maximum actual alphabet multiplicity two in this sample. All ten half-shift spectra have gcd two before normalization. The four largest-discriminant low-width trials yield no cross-layer collisions: the cutoff matters.

matrix-rigidity-replay.js reconstructs G,t over reduced BigInt fractions from ten non-axis-aligned 9-by-9 complete distance matrices, their shifted and scaled versions (2430 matrix entries). All originals and scaled versions are recovered exactly, all 810 shifted entries disagree with reconstructed distances. This is an algebra stress test independent of the conic argument, not a finite demonstration of the asymptotic hypothesis |A|>4K. Determinants are 25d in the selected coordinate bases. These are same-worker separate algorithms, not external independent review.

Proof review: the five-point circle argument uses strict |A|>4K and disjointness; two distinct pins are required, ensured by |B|>2K with K>=1. Two anchor bases are needed before solving rational coordinates. The field proof uses only label differences and invertible F-valued linear systems. The factor pair parity condition is necessary and sufficient, and the forest count prevents double counting losses when different adjacent layers share one label. The finite controls preserve n and either form/shape or ordinary near-square shape, not all physical endpoint radii. The positive construction is outside independent sign cubes, but does not improve grid scaling.

Latest foreground correction of 868 research declarations: archived audit checker-49008070188-log-audit.json reports 868 permitted axiom entries, zero problems, compiler/research rc=0; observed successful jobs 47454568642, 47457039329, 49008070188. The foreground owner retains aggregate verification. New Lean elementary interfaces in QuadraticFieldRigidity.lean have no holes but are uncompiled; local Lean unavailable, existing hosted workflow triggers only aggregate files and no scope to modify those under live claim. Full field rigidity and divisor arguments remain ordinary proofs. Site exact target open on readback. No official root proof, checker acceptance, site claim or publication. No upstream PR attempted.
