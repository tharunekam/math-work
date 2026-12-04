# Arbitrary subsets of a sum of two regular pentagons

**Computational proposition.** Let ζ=exp(2πi/5), let U be its five powers and let t range over all complex numbers. Every subset of U+tU with 16 through 25 distinct points and no collinear triple determines at least half its cardinality, rounded down, many positive distances.

One may delete any point of an odd-cardinality counterexample and still violate the bound at the resulting even cardinality. A chosen subset can be assumed to contain the anchor 1+t, as multiplying the whole grid by one fifth root and multiplying the parameter t by another reindex the two factors independently. The subset itself need have no symmetry. Different labels can represent the same point, in which case the graph search retains one physical representative. Every parameter with coincident labels is explicitly tested.

## Coefficients and the parameter surface

Put T=ζ+ζ⁻¹=(√5−1)/2 and K=Q(T), so T²=1−T. The positive square root specifies the physical embedding of K. Write t=x+yζ for real x,y and R=x²+Txy+y². A difference of two labeled sites has the form a+tb with a,b∈K(ζ). Put u+vζ=conj(a)b. Its squared length is the following linear form in W=(1,x,y,R):

$$N(a)+(2u+Tv)x+(Tu-(1+T)v)y+N(b)R.$$

Here N denotes complex squared modulus. For two such vectors, a+tb and c+td, write det(e,f) for the determinant of their real coordinate pairs in the basis 1,ζ. Its zero criterion agrees with Euclidean collinearity. Their area form has coefficients det(a,c), det(a,d)+det(b,c), det(a,ζd)+det(ζb,c), det(b,d), since multiplication by t scales area by R. The programs check all labeled differences and triples, producing 44 distinct distance forms and 193 projectively normalized area forms. Normalizing an area form by a nonzero K scalar preserves its zero set; distance forms are compared as actual values. There is no centered digit in this grid.

## Complete distance stratification

All integral coefficients are represented uniquely as pairs (a,b) for a+bT. Every nonzero vector over K can be represented by entries in Z[T]. Multiplying a vector by the algebraic conjugate of its first nonzero entry gives a rational first nonzero entry. Removing the common rational-integer factor of all coordinates and making that pivot positive gives a unique projective representative. Indeed scaling the input by any nonzero element λ∈K scales the intermediate vector by the rational number λ·conj(λ).

In the rank-zero case no distinct formal distances coincide. If the actual equalities generate one K-linear equation E·W=0, nonidentical formal lengths take the same value exactly when their restrictions to the full kernel of E agree. All 444 nonconstant distance-collision planes are included. Two independent equations E,F give an affine intersection line or an empty affine intersection. All 63,127 distinct projective exterior products E∧F are considered. Substituting a rational-over-K representation P+sQ of the line into dR=x²+Txy+y² (d is the homogeneous leading coordinate) gives a polynomial of degree at most two in s over K. The leading quadratic coefficient equals N(Q₁+ζQ₂) and is positive in the physical embedding unless both terms vanish. In the latter case the remaining equation is linear.

At a real root outside K, two affine forms agree precisely when their evaluations on P and Q both agree. Both irrational roots share the identical coloring and the identical collinearity restrictions. Roots in K are evaluated separately, with projective deduplication. This covers parameters also lying on third or further independent distance-equality planes. If zᵢ+t zⱼ=zₖ+t zₗ with different labels then t=−a/b; all 31 such parameter values are explicitly included. In the rank-zero and rank-one cases the area-equation test may ignore collinearities that hold only at special values of the parameter. This enlarges the collection of candidate subsets, so a negative result still excludes all physical counterexamples.

## Exact sign and square roots in the real quadratic field

For Δ=a+bT, its sign at the designated embedding is the sign of 2a−b+b√5. When the two terms have opposite signs, comparing (2a−b)² to 5b² resolves the sign exactly. This sign is applied before classifying a quadratic discriminant as real.

Suppose s²=Δ with Δ∈Z[T] and s∈K. Then s is integral by transitivity of integrality and hence s∈Z[T], the ring of integers of Q(√5). Write s=u+vT with u,v integers. Its field norm h∈Z must satisfy h²=N_K(Δ). For both integer choices of h, the trace L of s satisfies L²=(2a−b)+2h. Since s and −s have the same square, choose L≥0. If L>0, then Δ−conj(Δ)=L(s−conj(s)), giving v=b/L and u=(L+v)/2. Both must be integers, and the program resquares the resulting root. If L=0 then s=u√5, so b=0 and a=5u². These cases exhaust the possibilities for any discriminant in Z[T]. Thus irreducible real roots are retained as quadratic-extension lines, and every K-rational root is tested in K. This avoids using the nonphysical conjugate to decide whether the original real plane exists.

## Search and result

The 42,661 cases comprise one rank-zero case, all 444 single planes, 31,985 real irrational quadratic-line cases and 10,231 distinct K-rational points. On each case the finite graph solver collapses zero distances to unique sites and colors the remaining edges by exact equality of nonzero squared lengths. A counterexample with n even must have at most n/2−1 colors and include the anchor. The search iteratively removes any site whose most frequent n/2−1 colors cannot cover n−1 remaining neighbors. In its depth-first traversal it tracks the colors already consumed, removes candidates that exceed the budget or complete a forbidden triple, and bounds the number of edges required between selected sites and the remaining sites. All branches that can still meet the target are visited. The implementation derives from the independently reviewed double-hexagon graph search, with 25 vertices and exact two-integer field arithmetic for dot products.

The scan retained 1,279 fixed-size searches after the initial pruning, visited 15,313 recursive nodes and returned zero candidates. It ran with undefined-behavior sanitization enabled. Positive and negative finite-color controls test the graph recursion. Independent computations in Z[z]/(1+z+z²+z³+z⁴) check all 300 distances and all 2,300 signed areas at four parameters. The field-square and embedding-sign controls test 40,401 small algebraic integers. The result leaves unrestricted point sets open.
