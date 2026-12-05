# Split nodal square-radical family: exact full signed stress and finite residual parameter set

Ordinary mathematics, conditional on the prior arbitrary-core rigidity and propagation lemmas. Independent review and Lean formalization remain pending. This is not a proof of the unrestricted Erdős 104 target.

## 1. Rational normalization and the exact grid rule

The remaining nonflex normal form has a=s², b=2s, s real. In x=1, completing the square gives
```
(2h+t²)²=(1+t²)(t+s)²,  t=y/x.
```
Choose u,w with t=(u²-w²)/(2uw) and signed sqrt(1+t²)=(u²+w²)/(2uw). Then a homogeneous degree-three normalization, with a rational signed normal length, is
```
N(u,w)=(4u²w, 2u(u²-w²), u²w-w³+s u(u²+w²)),
d(u,w)=2u(u²+w²),    d²=N_x²+N_y².
```
These formulas result from h=(-t²+(t+s)sqrt(1+t²))/2 after multiplying by 4u²w. The map has no base points: at u=0 the offset is -w³, at w=0 the y coordinate is 2u³, otherwise x is nonzero. It is birational since away from the node and x=0, the signed root is (2h+t²)/(t+s) and u/w=t+sqrt(1+t²). The degree-three image is the given integral cubic. The node has two distinct real inverse images with t=-s.

Let v>0 satisfy s=(1/v-v)/2; this parametrizes every real s bijectively. Put u=v+z/v, w=1-z. The two node branches are z=0,infinity (ratios v and -1/v). Directly substituting the homogeneous triples at those two endpoints gives N(0)=-v⁴ times the coefficient of z³ in N(z). In particular, for a line restricted to this cubic parametrization the constant coefficient is -v⁴ times the leading coefficient. A line through three distinct smooth marks z in C* therefore has their product equal to v⁴, since its cubic polynomial has those roots and nonzero leading coefficient. Conversely the image of the three-dimensional space of linear forms is exactly the space of cubics obeying that coefficient relation: the map is injective since the curve is not a line, and the constraint defines a three-dimensional space. Hence the product criterion is also sufficient.

The full group-law stencil in these coordinates is z(A_i)=a0 r^i, z(B_j)=b0 r^j, z(D_k)=v⁴/(a0 b0 r^k). This describes the grids after the group origin is shifted to the real flex z=v^(4/3); no square-class argument is used.

## 2. Exact characteristic-zero full stress witnesses

Use a0=r, b0=r^20, r=2, and v=1,2,3,4,5. All these coordinates are rational. The accompanying modular certificate uses the prime 1000000007, checks the prime by trial division, and for each sample verifies nonzero chart x and signed length d, all 105 pairwise normal determinants, all 19 incidences and distinct centers, rank 18 of the 19-by-30 concurrency matrix with columns 0 through 17 independent, a nonzero omitted-cell stress entry, and the entire left-kernel identity. It computes the fifteen coefficients f_l=d_l sum_e lambda_e alpha_(e,l) |c_e|² in the same conventions as check-circular-acnode-sample.py.

Unlike the separate family tests previously sufficient in nonsquare cases, this certificate checks **all 2^14 full signed sums**, fixing the first sign positive. Every one is nonzero at each of the five rational samples, for 81,920 tests total. The modular inverses are defined, so the nonvanishing and nondegeneracies lift to characteristic zero. The normal lengths are genuine rational signed roots, not arbitrary choices in a residue field. A different sign of a real length merely permutes the tests. In particular this gives a real fixed-metric witness for the square-radical split nodal cubic a=b=0, and for four other distinct normalized parameters.

## 3. Generic parameter and step rigidity with explicit finite bounds

Use the degree <=132 denominator-cleared cofactor coefficients A_l in large-smooth-cubic-grid-rigidity.md, taking columns 0..17 and the chart x=1. The complete even product of the 2^14 sign choices with first sign positive, after substituting squared lengths, is a polynomial in the raw chart coordinates of degree at most d0=133*2^14=2,179,072. At all five samples it is nonzero by Section 2. The transfer between homogeneous raw normals and the x=1 chart uses the diagonal row and column rescalings and cancellation of offset normalization described in circular-acnode-all-steps.md. At these samples those factors are nonzero modulo the chosen prime. Thus there is no reliance on individual-family character separation.

First hold r=2. In the sample map, each of the first ten z coordinates is constant and the last five are constant multiples of v⁴. Multiply N(v+z/v,1-z) by 2v⁴ to remove denominators. Each of its homogeneous coordinates is a polynomial in v of degree at most 16 (expand using u=(v²+z)/v and s=(1-v²)/(2v)). This gives a common pole divisor of degree at most 16 for the chart coordinates of each label, including any pole at infinity. Summing over the fifteen labels gives degree at most 240. The sample sign product as a rational function of v is not identically zero (v=1 suffices), so its distinct zeros number at most 240*d0. Excluding also zeros of the chart sections gives at most 240*(d0+1)=522,977,520 excluded positive parameters, a very conservative finite bound. The five certified values are not excluded. We make no claim that the excluded set is nonempty, or that its elements are actual failures of local rigidity.

For each remaining v, let r vary in C*. The sample sign product is a nonzero rational function of r, by its value at r=2. The exponents in the fifteen z labels have total absolute value 250. The normalization maps have degree three; composing them with r->r^n gives degree at most 3|n|. Consequently a common pole divisor for all sample chart coordinates has degree at most 750. Counting zeros of the product and chart exceptions gives at most
```
B=750*(d0+1)=1,634,304,750
```
exceptional step values. For all other r, the complete signed-stress product for the two free basepoints is nonzero, since it is nonzero at the sample. This argument treats even genuinely square radicals; it does not need to separate family characters.

If an actual grid contains marks outside x=1, choose a real chart avoiding its finitely many marks; the same diagonal row/column transformations show nonvanishing as a rational function in the new chart. On each fiber in either basepoint, the ten varying marks have degree-one maps of the rational normalization, so the common pole-degree bound is 30 for raw chart coordinates. The two-fiber zero count in singular-cubic-interior-parity.md applies to the full sign product and gives a window with no vanishing signed stress whenever m>=L=30*d0+5=65,372,165. The existing arbitrary-core local rigidity and overlapping homothety then give the full-grid local conclusion for these good steps.

Apply smooth-cubic-all-steps-by-dilation.md verbatim to this multiplicative group: the first B+1 powers of the step are distinct by distinct diagonal labels. Select a power outside the exceptional set. A full admissible coarse L-by-L grid fits if
```
m >= (B+1)*(L-1)+1 = 106,838,038,208,351,165.
```
Its local rigidity forces the normalized split to vanish on the coarse grid, and the existing parallel-redrawing homothety for the original full grid propagates coincidence. Therefore the remaining split nodal family has the fixed-metric local conclusion for **all steps and all but finitely many normalized real parameters**, including the five exact samples, subject to the prior nondegeneracy hypotheses. These bounds concern only this restricted configuration and are deliberately loose.

## 4. Next genuine gap

The finite residual v locus is not classified. A promising next route is to replace r=2 by a second rational sample, and compare each individual signed numerator as a polynomial in v after exploiting projective covariance of the nodal stress; a rigorous resultant/gcd certificate would need a characteristic-zero argument controlling degrees and all common denominator zeros. Alternatively derive a universal signed witness by degeneration. The unrestricted density-to-geometry extraction and controlled scale remain open, as do reducible and degenerate configurations. No full-target check, PR or acceptance is claimed. The 104 pinned Lean helper declarations in 21 files remain unchanged.

Certificate: python3 check-split-nodal-full-stress.py, exit 0. Source SHA256 d2b661a43f90ce412714f79917e866ecef5d398a996e9482603773477abbc599; stdout SHA256 5b403cfd1d94b15510c0deb925f4560eaebf97849da4b2260dcff2a875ca8dba. Source Git blob 92338549ec2ee60a0f5cfbf681a0183011654418; stdout Git blob 005e73176e0ba597934bbfe09f6657aec7abdd50.
