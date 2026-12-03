# Lower bound for dense subsets of rank-two generalized arithmetic progressions

This is an independent pencil proof about a restricted class of witnesses. It uses the primitive-height inequality in `../construction/NONLINEAR.md`. The restriction here is an enclosing box of volume O(n); no assumption is made about the numerical sizes of its generators, offset, or elements.

**Theorem.** For every fixed C≥1 there exist c_C>0 and N_C such that the following holds. Suppose A is a set of n≥N_C distinct positive integers, and A is contained in

    {T + d i + e j : 0≤i<L, 0≤j<K}

for integers T,d,e, positive integers L,K, and V=LK≤Cn. Then at least c_C n/log n different primes divide its restricted pair sums. The parametrizing box need not be proper, and the generators may have arbitrary signs. One may also allow zero by deleting it and adjusting C and the final constant.

Assume the conclusion fails and pass to a sequence with n→∞, V≤Cn and k=|P(A)|=o(n/log n). For each number of A choose exactly one representing grid cell, and let A_max be the largest number. Put h=gcd(A_max+T,d,e)>0 using absolute gcd. Define the primitive affine form

    F(i,j)=(A_max+T+d i+e j)/h=u+D i+E j,
    H=2A_max/h.

Here 2A_max is divisible by h by substituting the representing cell of A_max, so H is a positive integer. The n−1 selected cells for numbers other than A_max have distinct integral values in [H/2,H], and each supporting prime of any such value belongs to P(A). Call these cells B. Also h divides 2T, because A_max is one of the box elements and h divides d,e and A_max+T. Consequently h divides 2a for every a∈A, and h/gcd(h,2) divides every a. All primitive pair sums of A are at most 2H. Therefore log H=O_C(log n) would contradict the previously proved polynomial-height inequality for our sequence.

**Contribution of noncollinear cells.** For any prime p dividing an F-value on B, the primitiveness gcd(u,D,E)=1 implies that at least one of D,E is a unit modulo p. Thus for any j≥1 the solutions of F=0 modulo p^j form a translate of an index-p^j sublattice of Z². Equivalently the determinant of two difference vectors between three solution points is divisible by p^j. In the case of noncollinearity, any nondegenerate triangle whose vertices are such points has area at least p^j/2.

For each p,j let B_{p,j} consist of the points of B with p^j|F. If m=|B_{p,j}| is noncollinear (meaning the point set is noncollinear), triangulate its convex hull with all m points as vertices. This has at least m−2 nondegenerate triangles, even when some points are collinear along edges: a planar triangulation of m vertices and b boundary vertices has 2m−2−b≥m−2 triangular faces. The hull has area ≤V. Thus p^j≤2V and m≤2+2V/p^j≤6V/p^j. All noncollinear levels together contribute to the logarithm of the product of the F-values at most

    6V Σ_{p^j≤2V} (log p)/p^j = O(V log(2V)).

One can obtain the last bound from Chebyshev’s θ(x)=O(x) and partial summation; prime powers of exponent at least two contribute O(1) to that sum.

**Contribution of collinear cells.** For each p the B_{p,j} are nested. All collinear levels with at least two points, if any, therefore have the same rational line direction. For a primitive direction v=(s,t), identified up to sign, let l_v be the maximum number of equally spaced grid points on a line of direction v within the enclosing rectangle. More precisely use

    l_v = 1+floor(min((L−1)/|s|,(K−1)/|t|)),

omitting the quotient with zero denominator. Put D_v=sD+tE. If direction v occurs then two distinct points in B have difference av for some nonzero integer a. Their F-values are distinct and in [H/2,H], so D_v≠0 and |D_v|≤H. Let P_v contain the primes whose collinear levels with at least two points have direction v. The sets P_v are disjoint.

Fix p∈P_v and put b_p=v_p(|D_v|). For depths j≤b_p, collinear levels contribute at most l_v b_p log p. Summing over p∈P_v bounds this part by l_v log |D_v|≤l_v log H.

For a collinear level j>b_p containing at least two points, write the lattice points on its line as z+a v. Their parameter a ranges over an interval with at most l_v integers. Any two parameters at this level satisfy p^j|(a−a')D_v, hence are congruent modulo p^{j−b_p}. Thus p^{j−b_p}≤l_v and this level contains at most 1+(l_v−1)/p^{j−b_p}≤2l_v/p^{j−b_p} points. After summation over p∈P_v and depths, this part is O(l_v log(2l_v)), using again the elementary prime-power reciprocal sum. Singleton levels over all p cost at most k log H, because the largest nonempty depth for p times log p is ≤log H.

There are at most k occurring directions. For any set of at most k directions that occur, write W=Σ_v l_v. The two coordinate directions contribute at most L+K. For the other primitive directions, l_v≥m≥2 requires 1≤|s|≤(L−1)/(m−1) and 1≤|t|≤(K−1)/(m−1). The number satisfying this is at most 4V/(m−1)². Consequently

    W ≤ L+K+k+Σ_{a≥1} min(k,4V/a²)
      = O(L+K+k+sqrt(Vk)).

Summing over the four disjoint types of levels (noncollinear, collinear at or below b_p, collinear above b_p with at least two points, and singleton) now gives

    (n−1)log(H/2) ≤ O(V log(2V)) + (W+k)log H + O(W log(2V)).

If min(L,K)→∞ along our sequence, then L+K=o(n) since V≤Cn. Also k=o(n) and sqrt(Vk)=o(n), so W+k=o(n). Absorbing this term gives log H=O_C(log n), the desired contradiction.

If min(L,K) is bounded along a subsequence, pass to that subsequence with shorter side ≤B fixed. Some long row contains r≥n/B of the selected vertices. Its long index interval has length ≤Cn=O_{C,B}(r). The one-dimensional argument is particularly simple. Normalize the anchor sums in this row as F_i=u+d'i, dividing by gcd of its affine coefficients, with all active sums in [H'/2,H']. Each prime selects a maximal-valuation index. Deleting the union of these at most k indices leaves a product dividing L'!, where L' is the long index span: relative to the maximizing index j_p, the remaining valuations of F_i are bounded by v_p(|i−j_p|), since p∤d'. The product of all such distances divides j_p!(L'−j_p)! and hence L'!, after shifting the index interval to begin at zero. The contributing row has r−1 distinct anchor sums, so

    (r−1−k)log(H'/2) ≤ log(L'!).

As k=o(r/log r) and L'=O(r), log H'=O(log r). As before the maximum primitive pair sum in the row is ≤2H'. The polynomial-height inequality contradicts k=o(r/log r). If no bounded-short-side subsequence exists, the shorter side tends to infinity, already covered above. This completes the contradiction proof.

In particular any sequence witnessing the root little-o statement eventually has no enclosing two-dimensional integer generalized arithmetic progression of volume ≤C|A| for any fixed C. This does not cover sparse subsets of larger boxes, higher-rank boxes, or unrestricted integer sets.
