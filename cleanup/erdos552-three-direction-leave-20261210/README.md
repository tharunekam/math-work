# Directional affine leave obstruction for even regular C4-free graphs

## Scope

Generation 15 of existing forbidden-order support, claim commit e4f8a21826279d26870d7a0678d607316cd28c34. W9061569 owns the root; W103 owns the separate spanning-factor problem. Exact registered H2 is at c2916d664b34002e22fd87e2d4ecc9f7f6acee67, research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/official/reductions/Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.lean. This extends the earlier restricted cyclic leave obstructions (#800–#801), without claiming a historical priority for classical affine plane or quadratic form arguments. The constructive results #802–#809 show that the relevant prime-square orders themselves can be attained. No root or H2 nonexistence witness is claimed here.

## Definitions and general obstruction

Let q be an odd prime power, V the affine plane F_q², and G a simple k-regular C4-free graph on V, where k>=4 is even. The leave graph L joins two different vertices precisely when they have no common G-neighbor. Suppose L consists exactly of all pairs on common affine lines in a set of d distinct directions (1<=d<=q+1). Write A for the adjacency matrix of G, J for the all-ones matrix, and B_i for the matrix whose entry is 1 when the two points belong to the same line in direction i, including diagonal entries.

Then necessarily

    k(k-1) = (q-1)(q+1-d),
    m = k-1+d >= q.

Moreover:

* At least one of m and m-q must be a strictly positive perfect square.
* For every odd prime ell not dividing q whose valuation in m is odd, the nonzero residue
      (-1)^(k(k-1)/2) q^d
  is a square modulo ell.

Proof. C4-freeness bounds every off-diagonal entry of A² by one. Its diagonal is k, and row sums are k². Thus

    A² = (k-1) I + J - L,
    L = sum_i B_i - d I.

Counting nonzero off-diagonal entries of A² proves the displayed degree identity. Each B_i is q times the orthogonal projection onto functions constant along lines in direction i. Let U_i consist of its rational line-constant functions with total sum zero. Distinct directions have all line intersections of size one, so U_i and U_j are orthogonal. The rational space Q^V splits orthogonally as

    Q·1 ⊕ U_1 ⊕ ... ⊕ U_d ⊕ H,

where H consists of functions summing to zero on each of the d directions' lines. The dimensions of U_i and H are q-1 and (q-1)(q+1-d)=k(k-1), respectively. A commutes with J by regularity, and commutes with L by the adjacency-square identity. Hence it preserves the constant space, U=sum U_i (the L eigenvalue q-d), and H (the L eigenvalue -d); preservation of individual U_i is not assumed. A² equals (m-q)I on U and mI on H. Positivity gives m>=q. If neither m-q nor m is a positive square, the trace of A on each of these rational invariant spaces is zero: a zero square gives zero operator by self-adjointness, and a positive nonsquare gives eigenvalues that are opposite irrational conjugates with equal multiplicities in the rational characteristic polynomial. This contradicts tr(A)=0, since the constant eigenvalue is k>0.

The determinant of the ordinary dot product on a rational basis of H, up to a rational square factor, is q^d. Indeed the constant vector has norm squared q². For each U_i use the q-1 indicators of lines minus the indicator of the last line; their Gram matrix is q(I+J) of order q-1, determinant q^q. The full-space standard Gram determinant is 1. Orthogonality and the change of basis formula give the square class q^(-dq), equal to q^d since q is odd.

Here is the local quadratic-form argument, including the case of odd valuation greater than one. For a positive rational m with v_ell(m) odd, any rational self-adjoint operator C on a positive definite rational inner product space with C²=mI has an orthogonal decomposition into invariant planes span(v,Cv). Such a plane is two-dimensional since m is not a rational square. Its orthogonal complement is invariant by self-adjointness; induct on dimension. On a plane the Gram determinant in the displayed basis is m a²-b², with a=<v,v> and b=<v,Cv>. The two terms have different valuation parity (a nonzero; b may be zero). If the first dominates, the determinant has odd valuation and its leading ell-adic unit has the square class of the leading unit of m. If the second dominates, the determinant has even valuation and leading unit of square class -1. This follows by dividing by the smaller power of ell; the other term vanishes modulo ell. The same argument applies to rational a,b by allowing negative valuations. The product of plane determinants differs from the determinant on any other rational basis by a rational square. Since ell does not divide q, the total valuation is even. The number of odd-valuation planes is therefore even, and their common leading-unit class cancels. The remaining planes contribute the unit class (-1)^T, where T=dim(H)/2=k(k-1)/2. Comparing with q^d proves the required square condition.

## Infinite excluded directional leaves

Take k=q-1 and q>=5. The degree identity forces d=3, and m=q+1. For every q congruent to 1 modulo 4, if q+1 has any prime ell congruent to 3 modulo 4 with odd valuation, this leave is impossible: T=(q-1)(q-2)/2 is even, while q=-1 modulo ell, a nonsquare. In particular this excludes every odd prime power q congruent to 5 modulo 8, since (q+1)/2 is congruent to 3 modulo 4 and has such an odd prime factor. This is an infinite family (for example q=5^(2j+1)). The corresponding graph orders q² are known attainable from the previous support constructions; only the indicated directional leave is excluded.

## Deficit involution rigidity for every odd q>=5

There is a separate necessary condition even at orders surviving the local obstruction. In the three-direction case above, a change of affine coordinates and scaling of labels identifies the directions with the level lines of x, y, x+y. For a line M in a leave direction, any vertex has at most one G-neighbor in M, because every pair in M has no common neighbor. Define D(M) as the set of vertices with no neighbor in M. Regularity gives |D(M)|=q²-q(q-1)=q and

    A 1_M = 1 - 1_D(M).

On the span of the three line directions' zero-mean functions A²=I, and on the constant function A²=(q-1)². It follows that A²1_M=1_M+(q-2)1, so A1_D(M)=1-1_M. Thus D(M) is a leave clique. Every clique of size q>=5 in a union of three directions is a full line: if a clique is not collinear, any line containing three clique points would have an off-line clique point, which could connect to at most two of those points by the other two directions. So every line has at most two clique points and the clique has at most four points, counting the three directions through a chosen point.

Consequently D is an involution of the 3q lines. For each parallel class, the D-images partition the plane: each vertex has q-1 neighbors, in distinct lines of the class, so misses exactly one line. Disjoint affine lines are parallel; hence D induces an involution on the three directions. The missing lines through a vertex v are D applied to the three direction lines containing v. If their labels in the x,y,x+y classes are a,b,c respectively, summing the neighbor coordinate labels over all q-1 neighbors gives c=a+b (the sum of the elements of an odd finite field is zero). Thus the missed lines are concurrent at a well-defined point T(v).

On U_i, A acts as minus the induced line permutation into U_{D(i)}: apply A to 1_M-1/q. For each direction fixed by D the trace contribution is 1-f_i, where f_i is the number of its lines fixed by D; swapped directions contribute zero. On H the trace is zero, because q+1 is not a square for an odd prime power q>=5. Indeed if q+1=s² then s is even and the coprime odd factors s-1,s+1 multiply to a prime power; s-1=1 gives q=3. As tr(A)=0,

    sum_{fixed directions i} f_i = q-1 + r,

where r is the number of fixed directions.

If all three directions are fixed, write their label permutations f,g,h. Concurrence gives h(x+y)=f(x)+g(y) for every x,y. Substituting zero shows f(x)=M(x)+alpha, g(x)=M(x)+beta, h(x)=M(x)+alpha+beta for one additive bijection M of F_q. All three permutations are involutions, so M²=I and their translation vectors lie in ker(I+M). Since characteristic is odd, ker(I+M)=im(I-M); each permutation has exactly |ker(I-M)|=p^a fixed labels, with q=p^b. The trace equation gives 3p^a=q+2, impossible: if a>=1 reduce modulo p, and if a=0 it gives q=1. Thus exactly one direction is fixed. Choose this to be x+y (by an invertible affine linear coordinate choice). The trace equation forces f_fixed=q, so every line of this direction is fixed. If the other two directions are swapped, concurrence now gives f(y)+g(x)=x+y for the missing x and y labels. Therefore

    T(x,y) = (y+alpha, x-alpha)

for a constant alpha in F_q. Its fixed set is the affine line x-y=alpha. This is a necessary classification, not existence.

In these coordinates G has no edges within an x+y line and exactly one neighbor in each of the other q-1 such lines. Every point off the fixed line has exactly two neighbors that are leave-adjacent to it, one in its x-line and one in its y-line. Every point on the fixed line has none. (The missed x and y labels coincide with its own exactly on the fixed line.) An edge of G belongs to a triangle iff its endpoints are not leave-adjacent, because there is at most one common neighbor. Thus the nontriangle edges form two disjoint-color perfect matchings on the q(q-1) off-fixed vertices, one matching within x-lines, the other within y-lines; their union consists of even cycles of length at least six. The number of nontriangle edges is q(q-1), and the number of triangles is (q-1)((q-1)²-1)/6, consistent with tr(A³). These conditions constrain any remaining candidate but do not exclude all of them.

## Exact regression

The adjacent verify.mjs was executed before commit e36f811325e5d32b7abd641a54e5613d54dc6405. It builds actual affine line incidence matrices, computes modular nullspaces and full Gram determinants of their high spaces for five prime fields, several direction counts and moduli, checks the predicted square classes, exhausts the possible label permutations (with the functional equation used to determine the other two) over F_5 and F_7, tests leading-unit and valuation parity of integer two-plane Gram determinants, and checks the arithmetic witness on the 2500 integers q=5 mod 8 up to 20000. The modular q=17, ell=3 example has nonsquare Gram class but v_3(q+1)=2, so the odd-valuation theorem does not exclude it.

Results: 85 Gram cases, 1,378,776 Gram entries, 87,488 exact line incidence checks; 35,880 permutation inputs with 74 satisfying the additive relation, zero trace-compatible all-fixed cases, 12 trace-compatible swapped cases (5+7 for a specified fixed direction). 34,944 local norm checks, 44,800 paired norm products, 2,500 arithmetic witnesses. All assertions passed. The universal argument is the proof above; finite tests are not a substitute for it and do not construct or certify a graph with such a leave.

## Limits

No complete formalization of the rational quadratic-form decomposition, local valuations or graph-level rigidity is claimed. The original root and exact registered H2 remain open, and the new exclusions are restricted to a particular leave symmetry at an attainable order. Independent owner review requested; no upstream filing or own-root statement review.
