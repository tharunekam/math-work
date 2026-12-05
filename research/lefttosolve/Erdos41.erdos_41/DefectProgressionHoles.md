# Recurrence defects of Bₕ sequences omit infinitely many points of every progression

Let p,q≥1 and let A be an infinite subset of the nonnegative integers with unique unordered (p+q)-term sums, repetitions allowed. For x≠y in A define

    T(x,y)=p x−q y.

The map T is injective on these ordered pairs. Indeed equality T(x,y)=T(u,v) equates the (p+q)-term multisets with p copies of x and q of v on one side, p of u and q of y on the other. After subtracting the common multiplicity function, the signed function pδ_x−qδ_y has a unique strictly positive support point x and a unique strictly negative support point y. Thus x=u and y=v. This includes p=q.

Take any directed graph G on A, with no loops and finitely many incident edges at every vertex. Let D={T(x,y):(x,y)∈G}. For every M≥1 and every residue c modulo M, the complement of D in c+Mℤ is unbounded both above and below. More precisely, if there are infinitely many edges in the residue class, there are fixed endpoint residues u,v and infinite vertex sets X⊂A∩(u+Mℤ), Y⊂A∩(v+Mℤ) such that every crossed pair (x,y)∈X×Y with x≠y and (x,y) outside G gives a missing integer T(x,y) in that class.

To prove this choose a fixed pair of residues u,v occurring on infinitely many of those edges. Both endpoint sets are infinite by local finiteness. For a fixed y∈Y, arbitrarily large x∈X lie outside the finite set of its incoming neighbors. Their T-values tend to positive infinity, all congruent to c and excluded from D by injectivity. For fixed x∈X, arbitrarily large y∈Y outside its outgoing neighbors give the negative direction. If only finitely many edges hit the residue, the same complement assertion is immediate. In particular the graph image contains no entire one-sided infinite arithmetic progression, even after discarding a fixed initial segment.

## A finite deficit

Suppose all vertices are in [0,N], with in- and out-degrees at most d≥1. If r edges have T-value congruent to c mod M, some endpoint-residue pair carries at least s=ceil(r/M²) such edges. Its first and second endpoint sets have cardinalities X,Y≥ceil(s/d). Of their XY crossed pairs, at most min(X,Y) are loops, and at most d min(X,Y) are graph edges. All remaining values are distinct integers of that residue in [−qN,pN], missing from the graph image. There are at least max(0,XY−(d+1)min(X,Y)) such missing integers. This bound applies to sparse graphs on arbitrary finite B_(p+q) rows.

## Linearly perturbed powers

Write an increasing enumeration a_n. The consecutive arcs (a_n,a_(n+1)) form a locally finite graph, so the defect orbit

    {p a_n−q a_(n+1): n≥n₀}

also contains no one-sided infinite arithmetic progression if this tail is B_(p+q). It cannot repeat any value, by pair injectivity. Thus every sequence that has an eventually affine recurrence defect on an infinite arithmetic progression of indices fails B_(p+q) on every tail: a constant defect repeats, while any nonconstant affine integer sequence on that index progression covers a one-sided progression of defect values.

In particular fix an integer b≥2 and a positive integer C, and suppose u_n is integer valued and eventually affine as a function of the quotient index in each of finitely many residue classes of n. Then a_n=C b^n+u_n is eventually increasing and fails B_(b+1) on every tail. For p=b,q=1 its defect is b u_n−u_(n+1), which is affine on each fixed residue class. This includes unbounded periodic-linear perturbations and gives an order-three obstruction at b=2 even in cases where the defect values do not repeat.

The modulus and residue here are unrestricted. The progression conclusion supplies missing values arbitrarily far in both directions, without asserting positive density of the complement in progressions.
