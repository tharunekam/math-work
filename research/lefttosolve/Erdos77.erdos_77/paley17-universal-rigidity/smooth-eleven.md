# The rank-eleven residue classes of an integral Paley fit

Consider a fitting matrix with the ordinary Paley graph P(17) off the diagonal and arbitrary diagonal. Let R be a complete discrete valuation ring with uniformizer π, residue field k of characteristic different from 2 and 17, and |k|=q when counting. Suppose a residue fit has rank exactly eleven. **Every lift to R/(πʰ) whose 12-minors vanish is obtained by lifting the two exceptional diagonal entries freely and setting the other fifteen equal to one Hensel-lifted spectral root.** There are exactly q^{2(h−1)} such lifts of each residue fit when k is finite. The statement also holds over ℤ₂ for each weight-fifteen binary diagonal.

The classification over fields in the adjacent README gives fifteen equal entries λ with λ²−λ−4=0 and two changed entries on a set S. Write μ=1−λ. The Paley matrix U=A+λI has rank nine, and

$$L=17(A+\mu I)-(8+\mu)J$$

is symmetric with UL=0. Outside characteristic 2 and 17 its columns span the eight-dimensional kernel. This follows from the Paley quadratic identity on the sum-zero space and the two distinct spectral roots. For a weight-fifteen binary fit take λ=1 and μ=0. In this case L=A, A²=A and the binary adjacency has rank eight, so again U=I+A has rank nine and the columns of L span its kernel. The base rank-eleven fit has the form M=U+D with D supported on S. The coordinate conditions x_s=x_t=0 on ker U give a subspace of dimension at least six; it lies in ker M. Since dim ker M=6, the two agree. The corresponding row kernel agrees because M is symmetric.

## Detecting all fifteen outside changes

The full affine group of square multipliers and translations has two orbits on pairs S. They have representatives {0,1} and {0,3}. For each choose column anchors u,v of L. Define a vector h_j indexed by the vertices i using the determinant of the 3×3 submatrix of L with rows s,t,i and columns u,v,j in this order. Expanding its last row makes h_j a linear combination of columns of L and its coordinates at s,t vanish. Hence every h_j belongs to ker M, over every residue field in question. This implication holds even if the selected two anchor columns happen to become dependent after reduction.

For each outside vertex i, form the row whose entries are h_j(i)h_l(i) for j≤l. The two pair orbits give 15 rows each. Selected 15-column minors of these rows have entries in ℤ[μ], μ²=μ+4. The original algebraic integer determinants and norms are recorded in smooth-eleven.json. Their absolute norms have gcd **17^154 in both pair orbits**. For the square pair the first two determinants give an extra 2^51; one additional determinant, with an independently chosen binary pivot set, removes that factor. Five determinants in total suffice. Therefore over every residue field of characteristic different from 17 the fifteen rows are independent in the following precise sense: if a diagonal vector z supported outside S satisfies Σ_i z_i h_j(i)h_l(i)=0 for all j,l and every anchor choice in the certificate, then z=0. At least one selected minor has nonzero norm in that field and hence nonzero determinant at the prescribed spectral root. The determinant computation uses exact fraction-free elimination in ℤ[μ]; its division routine checks both integer remainders at every step.

## Lifting a residue fitting matrix

The scalar λ lifts uniquely to a root in R, since 2λ−1 is a unit. The scalar fitting matrix A+λI at this lifted root has rank nine over the fraction field. For mixed characteristic this follows from the spectral identity and its multiplicities in characteristic zero. The same argument works in equal odd characteristic away from 17. At the binary weight-fifteen residue we use the odd root in ℤ₂ and the characteristic-zero identity. Setting the two entries in S arbitrarily therefore gives an actual lift whose 12-minors all vanish.

To prove uniqueness outside S, suppose agreement with this model holds modulo πⁿ for n≥1. Choose the model to agree with the proposed lift on S even modulo πⁿ⁺¹. At level n+1 their difference is πⁿdiag(z), with z supported outside S and entries in k. At their common rank-eleven residue the first-order change must vanish as a bilinear form on the left and right kernels. To see this, select an invertible eleven-row/eleven-column pivot minor and write the matrix in blocks B,C,D,E. Vanishing of all 12-minors is equivalent to E−DB⁻¹C=0. The derivative in direction T is the restriction of T to the left and right nullspaces, represented by multiplication by [−DB⁻¹,I] on the left and [−B⁻¹C;I] on the right. The error squares to zero at this lifting step, since 2n≥n+1. Apply the preceding determinant certificate to these restrictions. It forces z=0. Induction gives exact agreement on all fifteen outside sites through level h.

There are 272(q−1)² rank-eleven residue fits for a split odd good finite field: two possible majorities, 136 unordered site pairs, and two nonzero differences. Combining with the per-residue count gives 272(q−1)² q^{2(h−1)} lifts reducing to rank exactly eleven. A nonsplit residue field of odd characteristic different from 17 has no such rank-eleven fits. Higher-rank residue classes are outside the statement. For an integer prime power, a unit eleven-pivot and vanishing of 12-minors also give a factorization through eleven columns over the quotient. Lifting its two factors to integer matrices supplies an integer fitting representative of rational rank eleven.

## The binary residue field

Over ℤ/2ʰℤ the following table gives all fits with rank-eleven reduction and vanishing 12-minors.

| Modulus | Weight-three residue diagonals | Weight-fifteen residue diagonals | Total |
|---|---:|---:|---:|
| 2 | 680 | 136 | 816 |
| 4 | 5440 | 544 | 5984 |
| 2ʰ, h≥3 | 0 | 136·4^(h−1) | 136·4^(h−1) |

The executable eliminates all 131,072 binary diagonals directly to obtain the two possible weights. For each of the six affine orbits of marked triples, a unit 11×11 pivot leaves a 6×6 Schur complement. At precision e, its obstruction to lifting modulo 2^{e+1} is the existing Schur vector divided by 2^e modulo two. The change on toggling each one of the seventeen diagonal digits gives that variable's column in the linear system. The pivot selection uses only parities and the perturbations square to zero modulo 2^{e+1}, so these seventeen columns describe every possible lift. Gaussian elimination has rank fourteen for every weight-three representative. Each has exactly eight lifts modulo four, and the next system is inconsistent for each of the resulting 48 orbit-level representatives. The script evaluates the Schur complement of every reported positive lift directly. The weight-fifteen classes follow from the preceding exact two-parameter proof.

Run `node verify-smooth-eleven.js` and `node verify-dyadic-eleven.js` and compare the respective outputs with the checked-in JSON. The local algebra and the lifting proof are paper mathematics supported by these exact integer computations. The companion Lean precision theorems concern the general valuation deductions from the triple certificates.
