# The first mod-four obstruction with free graph diagonals

Let G be a finite ordinary graph, A its 0/1 adjacency. At precision 2^h the cost of G is the minimum rational rank of a (possibly directed) integer matrix whose ordered off-diagonal residues are those of A. The diagonal residues are unrestricted. For h=1 this equals ordinary binary free-diagonal fitting rank. For h=2 there is an exact second-bit test, and its first nontrivial graphs have six vertices.

## The radical pairing

Fix a parity diagonal d∈F₂^n represented by 0/1 integers, and set A₀=A+diag(d). Write r=rank_F₂(A₀ mod2) and K=ker_F₂(A₀ mod2). For x,y∈K put
$$ \beta_d(x,y)={\tilde x}^{\!\top} A_0\tilde y/2\pmod2, $$
using arbitrary integer representatives of the two vectors. The numerator is even. Changing either representative by twice an integer vector leaves its half unchanged modulo two, because the opposite vector is radical. This also shows bilinearity, including sums crossing the 0/1 representative choice. Adding the next diagonal bit 2·diag(t) changes this symmetric bilinear form by ∑t_i ℓ_i⊗ℓ_i, where ℓ_i is the restriction of coordinate i to K. The tensor is the bilinear form (x,y)↦x_i y_i; it is not a univariate square polynomial.

Choose a complementary subspace to K over F₂. The restriction of A₀ to it is nonsingular, since A₀ descends to a nondegenerate form on the quotient. Lift a basis of this complement followed by a basis of K to an integer matrix; it has odd determinant and thus is invertible modulo four. In these coordinates the leading block is invertible, both off-diagonal blocks are divisible by two, and the radical block modulo four is twice the matrix of the corrected β_d. The Schur correction to that radical block is divisible by four. Thus the number of nonzero Smith generators modulo four is precisely
$$ r+\operatorname{rank}_{\mathbb F_2}\left(\beta_d+\sum_i t_i\ell_i\otimes\ell_i\right). $$
Minimizing over both d and t gives the exact graph cost. In particular an optimal binary diagonal survives unchanged in rank through precision four exactly when the corresponding affine linear system for t has a zero form. The symmetric integral lift of the resulting residue matrix is supplied by [the Smith lifting theorem](sharp-modular-lift.md).

## First obstructions on six vertices

For each n=1,…,6 the certificate generates every labelled simple graph, reduces to permutation orbits, and checks *every* one of the 4^n diagonal residue vectors for each representative. It compares the radical formula to direct elimination over the actual ring ℤ/4 (as opposed to the field of four elements). Direct elimination splits off an odd diagonal pivot if available; otherwise an odd off-diagonal entry gives a unit two-by-two block with even diagonals. Once all entries are even, division by two followed by binary rank counts its nonzero generators.

The two algorithms agreed on all 676,900 diagonal comparisons, covering 208 isomorphism classes and 33,867 labelled inputs. There is no difference between the two precisions at n≤5. At n=6 exactly **three** isomorphism classes have different costs. Bit zero is pair (0,1); the remaining unordered pairs follow lexicographic order.

| Representative mask | Edges | Labelled orbit size | Rank mod 2 | Integral lift rank mod 4 |
|---:|---:|---:|---:|---:|
| 6654 | 10 | 45 | 2 | 3 |
| 7166 | 11 | 180 | 3 | 4 |
| 15870 | 12 | 15 | 2 | 3 |

The last graph is the octahedral graph K_{2,2,2}. The first is the doubled three nonzero binary dot-product profiles in dimension two. The supplied program derives the list without selecting graph families in advance.

## Delaying and combining jumps at any prime

A complete t-partite graph with at least two vertices in every part has precision-p^h cost t−1 when p^h divides t−1, and t otherwise (t≥2). Select one vertex per part for the rows and a different one per part for the columns. Their entire disjoint block is J_t−I_t. Its Smith factors are 1 repeated t−1 times, followed by t−1. The lower bound therefore holds even with arbitrary directed candidates and independently chosen diagonals. Conversely lift the symmetric t×t block with diagonal zero residue, then duplicate each profile across its part. No diagonal discrepancy or additional rank is introduced. More generally the same calculation gives the cost at any modulus m.

For a disjoint union of any finite number of these graphs the costs add at each **prime-power** modulus: the disjoint submatrix splits into blocks, and over the local ring the minimum number of image generators adds on direct sums. Block-diagonal lifts achieve equality. Taking t=1+p^j puts a one-unit increase precisely between precisions p^j and p^{j+1}. Taking several such components realizes any prescribed finite list of higher-bit jumps, with arbitrary multiplicities. This additivity assertion uses local prime-power moduli; some other composite moduli can merge different primary obstructions.

At the actual Ramsey-critical P17, a much smaller pair of explicit determinant certificates avoids exhaustive diagonal checks altogether. It gives ranks 8,8,9,9,… at the respective powers of two; see [the P17 calculation](paley17-precision.md). These finite precision statements are independent of a limit for diagonal Ramsey numbers.
