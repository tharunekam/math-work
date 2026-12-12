# Perron transport for nonregular leave components and a superlinear exception threshold

G23 continuation of mixed_component_concentration.md. This is an actual graph-level necessary condition, not a proof of the exact Erdős 552(ii) root. W103's rounded indicator cuts and W18's centered estimates retain their attribution. The new argument does not require a leave-clique packing or regular leave components.

## 1. Weighted commutator with arbitrary component degree profiles

Let G be finite simple C4-free, A its adjacency, g its degree vector, L its zero-codegree leave. Unique common neighbors give

    A^2 = diag(g-1) + J - L,
    (AL-LA)_ij = (g_i-g_j)(1-A_ij).

Take two distinct whole connected leave components K,J. Let L_K,L_J denote their adjacency matrices, r,s their Perron radii, and x,y strictly positive Perron vectors (a singleton uses radius zero and vector 1). With B=A_{K,J}, the whole-component assumption gives the entrywise block identity

    B L_J - L_K B = ((g_i-g_j)(1-B_ij))_{i in K,j in J}.

Multiply on the left by x^T and on the right by y. Symmetry of L_K and the two eigenvector equations yield the exact weighted identity

    (s-r) M = sum_{i in K,j in J} x_i y_j (g_i-g_j)(1-B_ij),
    M = x^T B y >= 0, W = (sum x_i)(sum y_j).

In particular, if every vertex of K and J has the same original degree k, then (s-r)M=0. Strict positivity of x,y and nonnegativity of B imply that r!=s forces B=0. This replaces the previous hypothesis of regularity of both leave components by no such hypothesis at all.

More generally, if g_i-g_j>=delta>0 for every cross pair (the original degree ranges are strictly separated, possibly nonconstant within each component), then

    (s-r) M >= delta (W-M).

If B is not complete, W-M>0, so r<s, M>0 and

    M/W >= delta/(s-r+delta).

For homogeneous components of different original degrees this inequality is an equality with delta their degree difference. If B is complete then M=W>0 and s=r. Since a C4-free graph cannot have a complete cross block with both sides of size at least two, strictly separated original degree ranges of two nonsingleton components force a strict inverse Perron-radius ordering. No spectral-radius regularity assumption occurs in this statement.

For equal original degrees and r=s, a nonzero B satisfies B y = alpha x and B^T x = beta y with alpha,beta>0: both images are nonnegative Perron eigenvectors and irreducibility makes the Perron spaces one-dimensional. Hence every vertex on each side has at least one original neighbor on the other side. Moreover, if J is regular with integer radius r, choose the primitive positive integer Perron vector u of K (an integer eigenvalue and a one-dimensional rational kernel guarantee it exists). Then B 1 = c u. Since the left side is integral and gcd(u)=1, Bezout gives c in Z; for a nonzero block c>=1. In particular max(u)<=k; a component with greater primitive height cannot have any such block to a regular component. These last structural observations are mathematical corollaries, not claimed separately formalized.

## 2. Spectral groups and exact exterior pair capacity

Select any nonempty family of whole leave components all of whose vertices have the same original degree k. They need not be regular in L. Let S be their union, E=V\S, e=|E|, M0=|S|. Group the selected components by exact Perron radius; let m be the largest group size and b=M0-m. Write D for the maximum original degree.

For different spectral groups R,T, no original edge joins them by section 1. Every cross pair has exactly one common original neighbor, because the two vertices are in different leave components; that common neighbor must lie in E, as no selected group can have original adjacency to two different spectral groups. Thus

    |R||T| = sum_{w in E} |N_G(w) intersect R| |N_G(w) intersect T|.

Summing across groups and using sum group_size^2 <= m M0 yields

    M0 b <= e D(D-1).                                      (1)

For each minority vertex v define a_v=|N_G(v) intersect E|. Its common neighbors with the m majority vertices all lie in E, so

    m <= (D-1) a_v.                                       (2)

Distinct minority vertices cannot share two E-neighbors. Counting ordered pairs gives

    sum_minority a_v(a_v-1) <= e(e-1).                     (3)

These are exactly the graph-level incidence budgets of the preceding regular-component theorem, but now for arbitrary leave components of common original degree, grouped by radius rather than degree. In particular the previous b<=2C^2 result under e<=Cd and d>=16(B+C+2) holds without requiring regular leaves.

## 3. Superlinear exceptional-set theorem

Suppose d>=32 is the original minimum degree and

    d^2-Bd <= N <= d^2+Bd, B>=0,
    d>=32(B+2), 32e<=d^2.

The maximum-degree two-walk bound D(d-1)<=N-1 implies D<=d+B+2<=33d/32. Also M0=N-e>=15d^2/16. Consequently D(D-1)<=2M0 and (1) gives b<=2e. Hence

    m=M0-b >= 7d^2/8,
    a_v >= (7d^2/8)/(33d/32) = 28d/33 >= 5d/6.

Since d>=32, a_v-1>=4d/5. It follows that a_v(a_v-1)>=2d^2/3. Applying (3),

    2 b d^2 <= 3e(e-1) <= 3e^2.                           (4)

Thus the quadratic minority estimate is valid when the exceptional set is much larger than linear. The explicit bound needs e<=d^2/32, not e=O(d). It applies to all selected components, including nonregular leaves.

## 4. Fixed-offset Ramsey midband: exact single-radius rigidity with e of order d^(3/2)

Fix j>=0, eta in {0,1}. Set

    N=(d+j)^2+floor((d+j)/2)+eta,
    d>=max(256,32(2j+3),4(j+2)^2),
    4e^2<=d^3.

Assume S is any nonempty union of whole leave components made entirely of original minimum-degree-d vertices. Set B=2j+1. Then the near-square bounds of section 3 hold, including 32e<=d^2 (since d>=256). The earlier exact degree estimate is valid directly:

    L0=N-1-d(d-1) < (2j+2)(d-1),
    D-d<=2j+1.

For every degree-d vertex v,

    deg_L(v)=L0-sum_{w in N_G(v)}(g_w-d)
            >= L0-d(2j+1) >= floor(d/2)-1.

Every selected component therefore has size >=floor(d/2). If there is a second Perron type, b>=floor(d/2), hence 2b>=d-1. But (4) and 4e^2<=d^3 imply b<=3d/8<floor(d/2), contradiction.

Conclusion: ALL selected components have the same exact algebraic Perron radius, even if none is regular. This is a genuine extension over the previous O(d) exception hypothesis: up to floor(d^(3/2)/2) exterior vertices are permitted. It does not assert that all selected components are isomorphic or regular.

Asymptotically, for fixed j and e=O(d^(3/2)), (1) gives b<=2e for sufficiently large d, and then (2) gives a_v>=d-O(sqrt(d)). Equation (3) shows b<=(1+o(1))e^2/d^2. A second radius entails b>=d/2-O(1), so necessarily

    e >= (1/sqrt(2)-o(1)) d^(3/2).

Equivalently, any fixed epsilon>0 and e<=(1/sqrt(2)-epsilon)d^(3/2) forces a single radius eventually. This is an asymptotic necessary condition, not a claim that the threshold is attained.

## 5. Maximal-radius and high-degree exterior rigidity

In the minimum-degree selection above, every leave degree is <=L0. If any selected component has Perron radius L0 (for example an L0-regular component), single-radius rigidity forces every selected component to have radius L0. For a connected nonnegative adjacency matrix whose row sums are <=L0, equality of the Perron radius with L0 implies all row sums equal L0: multiply L_K 1 <= L0 1 by its strictly positive left Perron vector. Therefore every selected vertex has leave degree L0 and has no original neighbor of degree >d by the exact leave-degree formula.

Put T={v:g_v>d}. Then T is contained in E and every original neighbor of each member of T lies in E. Distinct T vertices cannot share two such neighbors, so

    |T| d(d+1) <= sum_{v in T} g_v(g_v-1) <= e(e-1).

Thus in this maximal-radius subtype, linear exceptional sets allow only boundedly many high-original-degree vertices; and if e=o(d^(3/2)), they allow o(d). This conditional result is not a universal reduction to regular graphs.

## 6. Nonvacuous actual graph controls and exact replay

The nine-vertex simple graph with edges
(0,3),(0,7),(1,7),(1,8),(2,4),(2,5),(2,6),(2,7),(3,7),(4,7),(5,6),(7,8)
is genuinely C4-free. Its leave components are K={0,1,3,5,6,8}, and isolated vertices 2,4,7. K is K_{2,4} with Perron radius sqrt(8), nonregular leave degrees 2 and 4, and every vertex has original degree 2. The isolated vertex 4 also has original degree 2 but radius zero. The original cross block K to 4 is zero, with all cross-pair common neighbors routed through {2,7}. This explicitly exercises the new nonregular homogeneous-component case. The exterior is too large relative to d to fall under the large-degree contradiction.

The exact local audit checked 141 genuine C4-free graphs, 8,443 commutator entries, 200 leave components including 105 nonregular and two nonregular homogeneous components, 89 weighted integer-Perron ledgers (15 nonzero), 52 equal-original-degree component pairs (three distinct-radius zero blocks including the K_{2,4} control), 37 strictly separated degree-range pairs (14 strict inverse radius orderings, including nine involving a nonregular component), 62 spectral-group ledgers, 6,060 fixed-offset arithmetic profiles including 3,030 nontrivial superlinear exception profiles. The script uses exact characteristic-polynomial real roots and integer arithmetic, not numerical spectral comparisons. Two executions were byte-identical. It found no nonregular equal-radius nonzero block control; the primitive-height checks on actual graphs exercised regular cases only. The initial atlas-only audit found no nonregular homogeneous component; deterministic greedy C4-free search provided the added eight- and nine-vertex controls.

Local audit source SHA256 d16db0c6aa08cca1b92082a61e771e1861364020e46810d426b31632611c1734, Git blob 7aec6b21bc5fc43893c84e62ba5d0dfa78eb93ee; result SHA256 584f506077c7ed40f411138ea3552a95462b4fc61502a2363c70f3dd453ad3a0, Git blob a550653038258013fbf1ba382eb852676f24ffdd.

## 7. Formal status and limitations

PerronLeaveTransport.lean contains five public declarations: weighted finite rectangular transport (with eigenvector hypotheses), positive weighted mass annihilation, strict scalar radius ordering, finite near-square thresholds, and subquadratic exceptional-set exclusion. Strict pinned workflow 48926502935 job 150478181984 completed successfully on source commit afa96af4672754423b2ada102a3b50f25a8b4884, blob 552b22a2973ee65332de6f190c8ef829d9e36bad, source SHA256 80c001d627659509a174978987a72258f22ed4aa2a6b552a33af3a5aa52d30b8. All five use only Classical.choice, Quot.sound, propext. The full graph extraction, Perron-Frobenius application, asymptotic and maximal-radius corollaries are mathematical proofs, not end-to-end formalized. No claim of comprehensive novelty. The exact Ramsey root remains open.
