# The rank-ten disjoint opposite-plane family is impossible

In the weight-twelve-pivot problem with nonpivot square sum 282 and histogram (8,3,22,4), layout 12 is impossible under each of its eight choices of incidence signs. These are exactly the disjoint-plane patterns with rank-ten universal covariance. This closes an entire geometric layout in addition to the earlier fourteen rank-nine and four rank-eight exclusions.

## Complementary marked planes

This layout has two opposite double-maximum planes whose two lower points are both lights. The marked sets on opposite planes are disjoint. The planes themselves therefore share no projective point, since any common point of two vector hosts must be a short direction, and in each nonpivot host all four short directions are its displayed marks. The two vector three-spaces consequently span at least six dimensions. A model in rank seven would quotient the nonsingular ten-dimensional source by a kernel of dimension three; quotienting by one axis reduces the covariance rank by at most two. The final rank would be at least four, incompatible with the covariance of three independent negative marks. Rank six is the only possibility.

Use a projective coordinate frame consisting of three independent marks in each of those two complementary planes. The fixed eight marks contain the four maxima and four lights. Their six-dimensional covariance G₀ is nonsingular with square determinant. In each plane, three of the marks are a vector basis and the fourth has three nonzero coordinates in that basis. The determinant of its three-dimensional Gram matrix is 1 + 1 + 1 + 1 = 1 in F₃. The ambient covariance of the other four lights is UUᵀ, where the columns of U are four freely variable ternary six-vectors. The remaining point on each mixed plane is then determined by its fixed signed quadrangle relation. All eight changes from the original ten-dimensional coordinates are explicit and checked to be invertible.

## A four-variable restriction

Eliminating the off-diagonal block of the symmetric matrix with block rows [G₀,U] and [Uᵀ,−I₄] in two orders gives the forms

    G₀ ⊕ −(I₄+UᵀG₀⁻¹U)    and    (G₀+UUᵀ) ⊕ −I₄.

The required physical rank is three and its nondegenerate determinant is square. The ranks and determinant classes of the other blocks imply that I₄+UᵀG₀⁻¹U must have rank one and nonsquare nondegenerate determinant. Over F₃ it consequently equals −bbᵀ for a nonzero column b. For each light u one must have 1+uᵀG₀⁻¹u=−bᵢ², and each ordered pair of variable lights must satisfy uᵀG₀⁻¹v=−bᵢbⱼ. The enumerator uses all 728 nonzero vectors for each variable, before applying these necessary restrictions and the physical incidence tests.

For a candidate partial configuration, the original marks must form a cap. Each completed plane has nine distinct ordinary rays, identified directly on its six marked secants, and these ordinary rays must be disjoint from previously completed hosts. The same test protects the ordinary rays required on a remaining maximum-to-mark secant; the still-unfilled pair of maxima initially carries one shared obligation. After all four lights are assigned, the three negative rays are factored in the physical six coordinates and checked against the entire augmented configuration.

The eight masks retain respectively 128, 152, 152, 144, 144, 152, 152 and 192 augmented cores, or 1,216 in total. All exclude an internal pivot by their forced secants. With an external pivot, the six-space must contain exactly 19 marked rays, of which four are heavy. There are 26,880 compatible choices before the hyperplane inequalities, and exactly 1,536 afterward. None has the required distinct section partners for the four heavy marks. This last conclusion already holds before applying the additional hyperplane inequalities to the partners themselves.

Run `node rank-ten-direct-census.mjs` beside `standard-ten.txt` and `rank-ten-direct-census.json`. The checker reconstructs every candidate signed four-vector tuple and its individual section counts. Each output line gives core count, internal pivots, cap sections, hyperplane-compatible sections, partner graphs and final partner graphs. The universal 282 bound and the existence of an unrestricted design are separate questions.
