# Circular acnodes at the metric point: a fixed-metric stress witness and all-step rigidity

Ordinary mathematical deduction, conditional on the previously recorded arbitrary-core stress and parallel-redrawing lemmas; independent review and full Lean formalization pending. This is not a proof of the unrestricted Erdős 104 theorem.

## 1. A single real similarity normal form

Consider the second residual family in singular-cubic-interior-parity.md, with equation (x²+y²)h+C(x,y)=0 and C a real homogeneous cubic. For real unit normal (x,y)=(cos θ,sin θ), the offset h=-C(cos θ,sin θ) is the sum of a first and a third harmonic. Translating centers subtracts a first harmonic. The third harmonic is nonzero, since otherwise C is divisible by x²+y² and the cubic reducible. A real rotation and a nonzero uniform dilation bring the support to

    P(θ)=[cos θ : sin θ : cos 3θ].

These similarities preserve nonvanishing of the actual metric stress (under center translation the constant and linear terms in squared norms vanish by the two stress moments; dilation scales the remaining quadratic term). The usual normalization map is projection from the double point, with coordinate z=e^(2iθ) on the complex smooth group C*. Its omitted boundary points are z=0,infinity. To see the exact group grid rule, restrict a projective line U x+V y+W h=0 to P(θ) and multiply by 2e^(3iθ). The result is

    W(z³+1)+(U-iV)z²+(U+iV)z=0.

For a line meeting three distinct smooth points necessarily W≠0, and their z product is -1. Conversely three distinct nonzero z with product -1 determine such a line by their monic polynomial. Thus, with any a,b,r in C*, the labels

    z(A_i)=a r^i, z(B_j)=b r^j, z(D_k)=-1/(ab r^k)

have the required collinearities, and this describes the group-law grids (the origin z=-1 is a flex).

## 2. Square classes and separation of family stresses

In the chart x=1, q=1+(y/x)²=4z/(z+1)²; hence the square class is z. In any other linear chart it differs by a rational square. For a fixed complex nonzero step r, constants have square roots in C. In C(a,b), every A label has square class a, every B label b, and every D label ab. These are three distinct nontrivial square classes: the valuations at a=0 and b=0 show that a,b are independent. Thus on the degree-four radical cover with coordinates sqrt(a),sqrt(b), the three entire family contributions belong to distinct characters. A full signed stress is identically zero only if each family contribution is identically zero. This uses the boundary parity rather than incorrectly assuming that boundary points move under translations.

For fixed r it suffices to give one generic-nondegenerate grid witness that all 32 A-family signed sums are nonzero. Then no full signed stress function vanishes identically. In fact the sample below has all 96 family sums nonzero.

## 3. Exact witness in the fixed metric

Take a rational unit complex rotation v=(3+4i)/5, r=v². Use A angles nφ for n=1..5, B angles nφ for n=20..24, and D angles π/2-(21+k)φ for k=2..6, where e^(iφ)=v. All raw normals are rational unit vectors and h=x³-3xy² is rational. The product condition of Section 1 gives every designated incidence. The sample has a=r, b=r^20.

The accompanying check-circular-acnode-sample.py uses modular rational arithmetic at p=100003. It verifies nonzero x for all labels, all 105 pairwise normal determinants, all 19 exact incidences, distinct centers, rank 18 with columns 0..17 independent, a nonzero omitted-cell stress weight, the full left-kernel identity, and all 96 signed family sums. All denominators are nonzero modulo p, so these nondegeneracies and nonvanishing lift to the rational sample. The rational roots of the raw squared lengths are exactly 1. In the chart x=1, changing the representative of each support scales its incidence row cofactors and the corresponding offset column by nonzero factors: more explicitly, for scales c_l, the unscaled derivative row at e is multiplied by prod_(l in e)c_l with each offset column l additionally divided by c_l, and each angle column unchanged. Stress terms transform by the inverse support factor compensated by the length root, up to a possible orientation sign. Denominator-clearing row scales likewise cancel against the left-kernel weights. Thus fixed-column cofactor stress and the signed-family nonvanishing transfer to the chart x=1. This also explains chart independence of the following witness argument.

Use the polynomial cofactor coefficients A_l of large-smooth-cubic-grid-rigidity.md with the above fixed columns; degrees <=132. Form the even product of the sixteen A-family sums with A0 sign positive, substituting each square of the radical by q_l. It is a polynomial of degree <=2128. The modular witness proves that its specialization to a=r, b=r^20 is a nonzero rational function of r, since the sample is nonzero modulo p and the cofactor rescalings are defined and nonzero there. The use of a finite field is only a certificate of characteristic-zero nonvanishing, not a finite test of the claimed local theorem.

## 4. A finite exceptional step bound and removal by dilation

In the sample map the exponents of r in the fifteen labels have absolute values 1..5,20..24,23..27, with total 250. On P^1 the label maps have degrees |n|, and the chart section has degree 3. Thus a common effective pole divisor for all sample coordinates has degree <=750, including chart zeros. The witness product has pole degree <=2128*750. Counting zeros and all chart exceptions gives at most

    B=2128*750+750=1,596,750

exceptional steps on C*, independently of the real cubic (all these cubics are similar to the normal form). For any other r the A-character component is nonzero for every sign assignment as a rational function of a,b. The complete 2^14 sign product therefore is nonzero. If the actual grid has a label at x=0, instead choose an arbitrary real linear chart avoiding all actual labels: the cofactor stress in the new chart is the same rational stress up to a common nonzero factor and orientation changes, as in Section 3. The fixed column ranks are unchanged by these diagonal row and column rescalings. Consequently the product is still nonzero on the generic open set. No assumption that the actual labels avoid the x=0 chart is needed.

For each fixed step, the ten varying labels on either a- or b-fiber have degree-one maps on the rational normalization P^1, giving pole bound 30 exactly as in singular-cubic-interior-parity.md. The degree <=2,179,072 full sign product and the same two-fiber zero count give a nonzero window for dimension L=65,372,165. The arbitrary-core local rigidity and overlapping homothety prove full-grid local coincidence for every admissible grid of that size when r is not excluded. Now apply the coarse-grid argument of smooth-cubic-all-steps-by-dilation.md: if

    m >= (B+1)(L-1)+1 = 104,383,068,239,165,

the first B+1 powers of r are distinct by distinct original diagonal labels. One is not exceptional, and the corresponding L-by-L coarse subgrid is locally rigid. Its normalized limiting center split vanishes on that coarse subgrid; the full-grid parallel-redrawing homothety then implies that all original normalized centers coincide, contradicting the normalized split. This proves local rigidity at all sufficiently large nondegenerate real full group-law grids on a circular acnode at the metric point, for all orientations and all steps meeting the original distinctness requirements. The threshold is deliberately very conservative.

## 5. Scope

The other residual nodal family, b²=4a in the nonflex normal form, has genuinely square q on the normalization: the three-character argument above does not apply to it. It still requires a full signed stress witness or other obstruction; the separate nonzero family sums alone would not suffice. Reducible or degenerate arrangements, unrestricted extraction of such grids from positive density, and controlled metric scale remain unresolved. The root is still open. No new Lean checker receipt, official root check, or submission is claimed.

Certificate command: python check-circular-acnode-sample.py; exit status 0. Source SHA256 7664a37c548a3edb9ce6bb2010d431d7308c06cab4fc6cf77212eed0503798c3, stdout SHA256 36c6b87c2ef57418fcfdf27b5840b1b2d6acf9b8db1587ca2cc0212a2a5a7b88. Source Git blob 540e9cf24297a453ec53ea0fda97e4efa0c9636b, stdout Git blob 6e016d223851617b72717cc53a1e02ceb6525aa8. Existing 104 helper theorems in 21 files unchanged.
