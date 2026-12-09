# Coupling all equal-diagonal trapezoid products

For four distinct strictly convex pins A,B,C,D in cyclic order, suppose AC=BD=D0 and AB=CD=r. The triangles ABC and DCB have equal corresponding side lengths. Since A and D lie on the same side of BC, their correspondence is reflection in the perpendicular bisector of BC. Coordinates B=(-b,0), C=(b,0), A=(-a,h), D=(a,h), with a,b positive, therefore give

\[
|AD|\,|BC|=4ab=D_0^2-r^2.
\]

Rotating the roles gives the other opposite-side case. This identity applies at every repeated side rank.

## Quadratic identities

Write x_j for a squared distance level. Every fully fixed trapezoid contributes

\[
x_a x_b-(x_D-x_r)^2=0.
\]

The implementation expands these relations jointly in the quadratic monomials of the positive consecutive squared-distance gaps. The existing exact row-space positivity checker supplies every rejection. Its arithmetic overflow and iteration exits retain the branch.

## Product order before all ranks are fixed

The common product D0²-r² strictly decreases with r. For two trapezoids with side ranks r<s, the product from the first is larger. The largest allowed product for the first must therefore exceed the smallest allowed product for the second. Taking logarithms makes this a strict linear inequality in the positive successive logarithmic length gaps. Exact nonnegative-dependence certificates in positive-rank-cone.cjs test these inequalities jointly.

The implementation uses comparisons between different side ranks. Equal-product groups retain the independent checks already present in the other geometric propagators.

## Initial continuation experiment

Three independent 6,000-node continuations started from the existing midpoint-mode checkpoints. At orbit 748, starting at 130,000 nodes, the two added tests made no rejection. Orbit 774, also starting at 130,000, produced twelve extra logarithmic-order rejections. Orbit 780, starting at 966,000, produced four logarithmic-order and three quadratic-row-space rejections. The final frontiers were respectively 8,15,14.

Those experimental runtime states were lost during a runtime replacement before their commit. They are recorded as diagnostics. Fresh replay checkpoints will provide the durable search coverage. All ten connected eleven-diameter orbit checkpoints remain durable at 130,000 nodes, and orbit 780 remains durable at 941,000.
