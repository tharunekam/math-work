# Closing the rank-two completion-defect case at D=5 and D=7

Continuation of odd_square_completion_defect.md and odd_square_rank_two.md. All hypotheses and notation are those of actual odd-square high-mean saturation. No root proof or full saturation exclusion is claimed.

Assume rank(E_C)=2. By the rank-two argument, its support consists of I+,I-,J+,J- of sizes x,x,y,y, where x,y>=a=(D-1)/2, with E_C=u v^T+v u^T for u=1_{I+}-1_{I-}, v=1_{J+}-1_{J-}. Positive entries join like signs across the parts and negative entries join opposite signs across them. X u=X v=0. Each supported vertex in I has at most x high neighbors: every such neighbor must meet the opposite sign group within I, and each opposite-sign vertex can share at most one neighbor with it. The analogous bound in J is y. Thus when x=y=a every supported vertex lies in U (t=a).

## D=5
Here |C|=9, so 2(x+y)<=9 forces x=y=2. Each of eight supported columns of X has sum 2 and the remaining column has sum at most 3. On the other hand each of ten H rows has C-neighbor count a or a+1: subtract t and A1_M=2 1_U from its degree D+1. Therefore total X is at least 20 and at most 19, contradiction.

## Cross-intersection refinement
Two cross-intersecting families of distinct two-element sets, each of size >=3 and one of size >=4, have a common label. To see this, if either family contains disjoint pairs {r,s},{t,w}, the other is contained in the four cross pairs. If it contains all four, the first family has size <=2. If it contains exactly three, they form a three-edge path and the only two-sets hitting all three are the three pairs of another path. Both families then have size exactly three. Otherwise both are pairwise intersecting, and a pairwise-intersecting family of size >=4 is a star. Hitting three distinct leaves requires the center.

If both sizes are three and there is no common label, the families are either the same triangle, or two paths on the same four labels. In the latter case, name disjoint pairs in one family rs,tw, and the other family rt,rw,st (relabel to put the omitted pair at sw). The first family must be rs,tw,rt, by direct enumeration of two-sets hitting all three. In either case the label sets used and their label multiplicities agree between the two families; on a path these multiplicities are 2,2,1,1.

## D=7
Here a=3 and every label has capacity D-2=5. Apply the refined cross-intersection fact to I+,J+: if either size is >=4, their common label has >=6 occurrences, impossible. Thus x=y=3. The twelve supported vertices lie in U.

Put y0=|M intersect T|. Counting H-M original edges in both directions, 2(h0-|H intersect T|)=a(D+1)+y0. Since |T|=h0, it follows that |C intersect T|=a^2+a-y0/2. With |C|=20 and twelve supported vertices in U, this is <=8. Since y0<=8, equality is forced. All M and all eight nonsupported C vertices are in T. In particular A_MM=0, S=A_MC has row sum 3, supported column sum 2 and zero other columns. Every supported vertex has exactly one C neighbor in A_CC (degree 6 minus 3 high and 2 middle neighbors).

Q=J-SR^T has row sum 2 and even nonpositive diagonal 1-u_m where u_m is the positive odd unmatched count. The new-new defect satisfies G=S E_C S^T; G_mm=sum_j Q_mj^2-2. The three vertices in each S row have pairwise nonnegative E entries because they share an original middle neighbor. Among three such vertices at most two unordered pairs are positive, since E is supported on a bipartite cross block. Thus G_mm<=4 and sum Q_mj^2<=6. If Q_mm<=-2, then Q_mm(Q_mm-1)>=6, contradicting sum_j Q_mj(Q_mj-1)<=4 since each summand is nonnegative. Consequently Q_mm=0, and u_m=1 for every m.

Every label occurs among supported vertices, since u_m=1 and S has no nonsupported columns. The positive cross families I+,J+ and I-,J- are triangles or paths by the classification above; their two label universes are disjoint because negative cross pairs have disjoint label sets. There are eight labels total, all used, so both universes have size four and both pairs of families are paths. Write sigma_b=+1 or -1 for the universe of label b, and d_b=1 or 2 for its path multiplicity. Thus R u=R v=(sigma_b d_b)_b and sum_b d_b=12.

Use the symmetric integer completion B and its defect Delta=W E_C W^T from odd_square_completion_defect.md. Let U0=Wu and V0=Wv. The rank-two image of Delta is invariant under B because B commutes with Delta. Its rational kernel contains the constant vector, where B has eigenvalue 8. On the rest of the kernel B^2=7I. Since the kernel is rational and invariant and sqrt(7) is irrational, the multiplicities of its conjugate eigenvalues are equal. Hence the trace of B restricted to the kernel is 8. The full B is hollow (including Q), so the trace of B restricted to the image is -8.

In the image basis U0,V0, reading C coordinates gives the action of N=A_CC-R^T S on the basis u,v. These vectors are orthogonal and each has squared norm 6. Therefore the image trace equals
    (u^T A_CC u+v^T A_CC v - u^T R^T S u-v^T R^T S v)/6.
The original C-C degree of every supported vertex is one, so the first two terms sum to at least -12. The last two terms sum to sum_b sigma_b d_b (S(u+v))_b <= 3 sum_b d_b=36. The trace -8 forces equality in both bounds. Since all d_b>0, each row of S consists entirely of supported vertices having its own sign sigma_b.

Across opposite label universes Q has entry 1, because S is sign-pure. These give four ones per row. The four remaining integer entries have sum -2 and squared norm >=2 (q^2+q>=0 for integers). Since the total squared norm is at most 6, equality holds and G_mm=4 for every row. Thus each row of S has exactly two positive unordered E pairs, splitting its three vertices between I and J as 1 and 2. Each of six I-supported columns and six J-supported columns has sum 2. Consequently Su and Sv each have four absolute entries 1 and four absolute entries 2. Their squared norms are both 20, and their inner product is 16 (same signs, product 2 on each of eight rows). Therefore
    ||U0||^2=||V0||^2=26,   <U0,V0>=16.
Also U0,V0 have zero sums, by the supported column sums of S. Since Delta=U0 V0^T+V0 U0^T, the nonzero vector U0-V0 has Delta eigenvalue -10. But B^2=7I+J+Delta, so B^2 has eigenvalue -3 on this vector, impossible for symmetric real B. Equivalently its quadratic energy is -60, contradicting a squared norm.

Combined with the large-D argument and the D=3 support contradiction, rank(E_C)>=3 and nullity(X)>=3 for all possible odd-square high-mean saturated witnesses. D=3 itself is impossible. These are actual graph constraints, not an unconditional exclusion for D>=5, nor a resolution of H2. The full graph derivation is mathematical; the accompanying Lean modules certify selected finite-sum and algebraic steps only.
