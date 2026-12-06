# Physical sparse pivots through order thirteen

Scope: ordinary mathematical proof, with finite arithmetic corroboration and unverified Lean arithmetic helpers. Not a proof of MO-364725. Continuation of the order-twelve checkpoint 5b1587997e5f77c2d7b56cd5eba59cf4f002f527.

**Theorem.** Every nonsingular nonempty square restriction of an oriented simplex boundary with order at most thirteen has a row or column of degree at most two. In particular the absolute determinant of an order-thirteen restriction is at most 32, using the established order-twelve bound 16. All finite grounds and all grades are allowed.

Assume every selected row and column has degree at least three. For a selected chamber F with d selected ridges, choose two other chambers through each of its d ridges. The 2d neighbors are distinct, each of form F-i+x for an omitted vertex i and an external x. Each neighbor uses at least two outside rows; such a row has form F-{i,j}+x and can lie in at most two chosen neighbors. Consequently there are at least 2d outside rows, and 3d <= N. Thus d <= 4. Complementation gives the same bound for rows.

## Degree four: one-slack argument

If d=4, N is 12 or 13. Fix eight chosen neighbors. Write o for the number of selected rows outside F, c for the number covered by the neighbors, and e for their incidence count with the outside rows. Then 8 <= c <= o <= 9 and 16 <= e <= 2c. Call a covered row F-{i,j}+x a type row. The only chambers with one vertex outside F that contain this row are F-i+x and F-j+x. There are N-9 extra chambers, besides F and the eight neighbors.

If c=o, all outside rows are type rows. An extra chamber with two outside vertices has at most two such ridges (delete either external vertex) and no ridge in F. A chamber with more outside vertices has no selected ridge. An extra chamber with one outside vertex has at most one ridge in F, so it needs at least two outside incidences. The total available slots for such extra chambers are at most 2o-e <= 2, since every type row has only two possible one-external-vertex cofaces. Hence at most one extra chamber is possible, but N-9 >= 3. Contradiction.

Otherwise c=8, o=9, e=16, N=13, and every covered row is in both of its possible one-external-vertex cofaces. There is exactly one exceptional outside row R not covered by the neighbors. An extra chamber with one external vertex meets at most one ridge in F, none of the covered rows, and at most R: degree at most two. An extra chamber with at least three external vertices meets no covered row and at most R. Thus each of the four extra chambers has exactly two external vertices and must meet R as well as two covered rows. Such a chamber has exactly two possible ridges with one external vertex; both must be covered. Hence R must have two external vertices. Write R=F-{i,j,k}+{x,y}. Its cofaces with exactly two external vertices are obtained by adding i, j or k, at most three choices. This contradicts the four distinct extra chambers.

Degree four is impossible. Complementation applies the same argument to row degrees. Every selected incidence degree is now three.

## Cubic components: excluding the new order-thirteen label profile

In a connected cubic component let n be its equal number of rows and columns. For a varying label x let a rows and b columns contain x, put c=n-b and s=b-a. The edges adding x are a matching of size 3s, so s>0 and a,c>=2s. Counting pairs of x-containing rows through columns, using the uniqueness of a common coface, gives 3(a-s)<=a(a-1)/2. The complementary inequality is 3(c-s)<=c(c-1)/2. Also n=a+s+c<=13. Thus s=2 or s=1 with n=13 and a=c=6. (For s=1 the pair inequalities and a,c>=2 give a,c>=6.)

In the new s=1 case there are seven x-containing columns: three contain exactly two x-containing rows and four contain exactly three. Their pair count is 3+4*3=15, exactly all unordered pairs of the six x-containing rows. Each pair therefore has a common selected coface. The six equal-size rows are a clique in the Johnson graph: each pair differs by one element.

For completeness, any such clique of equal-size r-sets is a star or a top. Choose distinct A,B, put I=A intersect B and U=A union B. Every other clique member either contains I or is contained in U: to differ by one element from both A and B while missing an element of I, it must contain both A-I and B-I and all but one element of I. A member containing I but not contained in U intersects a member contained in U but not containing I in exactly r-2 elements, impossible. Thus either all contain I or all lie in U.

In the star case any chamber can contain at most two of these distinct rows, since their common core has size r-1 and a chamber has size r+1. This contradicts the four columns containing three. In the top case any common coface of a pair equals U, contradicting the seven distinct columns each containing a pair. Thus s=1 cannot occur.

Every used label now accounts for exactly six edges. If v labels vary, 3n=6v, with 10<=n<=13, hence (n,v)=(10,5) or (12,6). Connectivity makes all other labels constant; remove the constant-present labels and ignore absent ones. Incidence signs change only by row and column signs, as in the predecessor. The full simplex boundary on v vertices has rank at most max_k binomial(v-1,k-1), namely 6 for v=5 and 10 for v=6. Both are strictly less than n, so the component is singular. This contradicts nonsingularity of the full square, which is block diagonal after ordering components.

Laplace expansion along the resulting sparse pivot bounds an order-thirteen determinant by twice the order-twelve bound. The proof does not imply the existence of unit-index bases in rank thirteen, or any solution of the unrestricted root.

The seven Lean candidates formalize scalar counts only. check_slack.py exhausts the small scalar profiles and checks the star/top dichotomy independently on a finite eight-label model; the ordinary argument above, not that finite model, establishes the arbitrary-ground claim.
