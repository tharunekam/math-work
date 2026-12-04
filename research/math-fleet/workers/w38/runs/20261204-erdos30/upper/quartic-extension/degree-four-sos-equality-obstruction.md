# A degree-four sum-of-squares obstruction for the Sidon Boolean equality encoding

For the sequence in degree-four-spatial-completion.md, there is no degree-four sum-of-squares refutation of the following equality system over the reals. This consequence uses the positive pair moment matrix and exact margins from that construction. It is an ordinary proof.

## Polynomial system and degree convention

Use variables X_0,...,X_(n-1). The equality generators are

1. X_i^2-X_i for each site i.
2. sum_i X_i-k.
3. X_a X_b X_c for 0<=a<b<c<n with a+c=2b.
4. X_a X_b X_c X_d for 0<=a<b<c<d<n with a+d=b+c.

The Boolean solutions describe k-element Sidon subsets of the interval. Equal differences between distinct ordered positive gaps have either three endpoints forming an AP or four endpoints satisfying the displayed parallelogram relation. Conversely either forbidden pattern repeats a positive difference.

A degree-four refutation is an identity in the full polynomial ring of the form

-1 = sum_j s_j(X)^2 + sum_g h_g(X) g(X),

where every s_j has degree at most two and every individual product h_g g has total polynomial degree at most four. For the four generator types above, the allowed multiplier degrees are respectively two, three, one and zero. Polynomials and coefficients may be arbitrary real numbers. The proof also permits the two separate color-cardinality equalities, each with a multiplier of degree at most three.

## The separating functional

Fix any parameter in degree-four-spatial-completion.md. Define a linear functional L on polynomials of degree at most four by

L[product_i X_i^(alpha_i)] = y_{i:alpha_i>0}.

This is defined on ordinary monomials before combining coefficients. Repeated variables are reduced by their supports. The empty monomial has L[1]=1.

For any polynomial s of degree at most two, Boolean reduction gives a coefficient vector indexed by subsets A of size at most two. If its entries are c_A, then

L[s^2] = sum_(A,B) c_A c_B y_(A union B) >= 0

by the positive semidefinite moment matrix.

It remains to verify every permitted generator multiple. By linearity it suffices to use monomial multipliers. Let S be the support of such a monomial.

- Boolean equality. Multiplying X_i^2-X_i by any monomial of degree at most two gives terms with identical supports. Their L values cancel.
- Cardinality equality. For |S|<=3, the exact margin identity gives sum_(i outside S)y_(S union {i})=(k-|S|)y_S. The indices inside S each contribute y_S. Thus L[X^alpha(sum_i X_i-k)]=0. The same calculation with one parity color at a time proves the optional color equalities.
- AP equality. A degree-zero or degree-one multiplier leaves either the AP support itself or a four-set containing that AP. Both moments vanish.
- Four-site equality. Only constant multipliers occur. The forbidden four-set moment vanishes.

Applying L to a proposed refutation now gives -1 equal to a sum of nonnegative real numbers. This proves the obstruction for every parameter of the sequence.

In particular the degree-four equality relaxation admits a fixed size

k > sqrt(n) + n^(1/4)/(4sqrt(K)),   K=2^20.

This statement concerns the displayed polynomial encoding and degree convention. Adding P_d<=1 as an inequality with affine-square localizers strengthens the degree-four relaxation. The separate missing-difference-localizer-obstruction.md shows why that additional family changes feasibility for these particular moments. The asymptotic bound for actual Sidon sets remains open.
