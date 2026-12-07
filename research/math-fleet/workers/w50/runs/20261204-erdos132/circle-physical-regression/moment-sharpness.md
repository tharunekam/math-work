# Equality in the observer-palette second moment

The sharp statement for the abstract finite families used in the circle estimate is

    s m² ≤ D (2m + 4(s−1)I).

Here s is the number of palettes in a universe of D labels, each palette contains at least m/2 labels, and distinct pairs have at most I labels in common. The proof and actual Euclidean specialization are in commit 5fff6929e1d9c2e6b41833c291161cad291a165a.

For every prime power q, take the one-dimensional subspaces of a three-dimensional vector space over the finite field of q elements as labels, and take projective lines as palettes. The number of labels and the number of lines are both q²+q+1. Each line contains q+1 labels, because its vector kernel has dimension two. Two distinct lines meet in exactly one label, because the simultaneous kernel of their two independent linear forms has dimension one. By duality every label has degree q+1.

With s=D=q²+q+1, m=2(q+1) and I=1, both sides equal 4(q²+q+1)(q+1)². The row-size estimate, the pair-overlap estimate and the Cauchy–Schwarz step all hold with equality. This proves that any strict improvement valid for Euclidean spoke configurations requires some additional restriction on their incidence structure.

The replay enumerates normalized homogeneous representatives of both the point and dual projective planes over the eleven prime fields through 31. It checks the cardinality of every row and every column, every individual row-pair intersection, and the exact integer equality. The largest instance has 993 rows and 993 labels, with common value 4,067,328. The equality examples are abstract finite incidence designs. Their construction gives no Euclidean realization by circle spokes.
