# Leave-support rigidity: sparse exceptional leave degrees

W9061569 G23, continuation of leave_range_rigidity.md. The centered bound is
the existing W18 result; the new deductions below concern the support
rather than the range of the leave-degree deviations. They concern actual
simple C4-free graphs, not a proposed Gram factor. No root or priority claim.

## 1. Finite support budget

Let N be the order, d>=2 and D the minimum and maximum original degrees,
g the degree vector, mu its mean, and ell the leave-degree vector.
Fix any leave value l0, and put U={v:ell_v=l0}, u=|U|>0, m=N-u.
Choose g0 to maximize the multiplicity of g on U. Let q0 count the vertices
of U with degree different from g0. Let S={v:g_v!=g0}, s=|S|, and split S
into its positive and negative degree gaps relative to g0. Call their
sizes p>=q, exchanging signs if necessary. Let R=D-d and
K=N-2-d(d-2). All original degrees are integers.

By the inherited adjacency-square and centered norm identities,
    sum_{i<j}(ell_i-ell_j+(mu-1)(g_i-g_j))^2
        <= K sum_{i<j}(g_i-g_j)^2.
Indeed for zero-sum x, ||Ax||^2<=sum_i(g_i-1+ell_i)x_i^2<=K||x||^2,
using ell_i<=N-1-(d-1)g_i. Write W_U for the degree pair energy restricted
to U, W_B for all remaining degree pair energy, and c=(mu-1)^2-K.
Then c W_U <= K W_B. Since the degree classes on U have maximum
multiplicity u-q0, the number of unequal unordered pairs there is at
least [u^2-u(u-q0)]/2=u q0/2. Each has squared degree gap at least one.
Also W_B<=m N R^2. Thus whenever c>0,
    q0 <= 2 K m N R^2/(u c),                      (1)
    s <= m+q0.
This uses W18's centered estimate and retains only the energy inside a
single leave class.

Put l*=N-1-g0(g0-1). For every vertex outside S the exact local identity is
    ell_v=l* - sum_{w~v, w in S}(g_w-g0).         (2)
There is at least one vertex in U outside S and outside the union of
neighborhoods of S if N>m+s(D+1). Hence in that case l0=l*.

### Baseline branch: l0=l*

Let a_v and b_v count original neighbors in the two signed sets of S
of sizes p and q, respectively. All pairs of distinct vertices have at
most one common neighbor, hence
    sum_v a_v b_v <= p q,
    sum_v a_v(a_v-1) <= p(p-1).
For pure-sign rows a_v>0,b_v=0 let T be the sum of a_v, and J their count.
The rows with b_v>0 use at most p q positive incidences, so T>=p(d-q).
Cauchy gives T^2<=J(T+p(p-1)). If p>=1 and d>q, monotonicity of
T^2/(T+p(p-1)) on T>=0 implies
    J(d-q+p-1)>=p(d-q)^2.
Each pure-sign row outside S has a nonzero surplus in (2), hence cannot
belong to U. Thus
    (m+s)(d-q+p-1)>=p(d-q)^2.                    (3)
This retains the signed incidence geometry even if mixed-sign rows
cancel. No assumption of a one-sided degree distribution is used.

Independently, let t_v=a_v+b_v. The exact ordered-pair count
sum_v t_v(t_v-1)<=s(s-1) and sum_v t_v>=sd imply that the number of rows
with t_v=1 is at least sd-s(s-1). These rows, unless in S, also fail
the baseline leave equality. Therefore
    m >= s(d-s).                                 (4)
When s=1, the lone exceptional vertex of degree D0 has all D0 neighbors
different from l*, and its own leave degree is
N-1-(g0-1)D0, also different (g0>=2, D0!=g0). Every other vertex has leave
degree l*. Consequently in the baseline branch
    m=D0+1                                      (5)
exactly when s=1.

### Cover branch: l0!=l*

Let U0=U minus S. Every vertex in U0 must have at least one original
neighbor in S by (2), so
    N-m-s <= |U0| <= sum_v t_v <= sD,
    s(D+1) >= N-m.                              (6)
Put h=l*-l0, E=sum_v t_v-|U0|. Every u in U0 with t_u=1 has a unique
neighbor in S of original degree g0+h. All incidences from exceptional
vertices with a different gap therefore go either outside U0 or to
rows with t_u>=2. There are at most 2E such incidences: for a row in U0
with t_u>=2, t_u<=2(t_u-1), while rows outside U0 contribute t_u to E.
If w is the number of vertices of S of degree other than g0+h, then
    d w <= 2E <= 2[s(D+1)+m-N].                  (7)
In particular the number of multi-neighbor rows in U0 is at most E.
These are exact inequalities for actual graphs.

## 2. Explicit near-Ramsey support rigidity

Fix a positive integer B and assume N<=d^2+B d. The local row bound
implies N>=d^2-d+1 and D<=d+B+1 for d>B+1. Also K<=(B+2)d.
Assume d>=2(B+4), and m<=d. Then u=N-m>=N/2 and
c>=(d-1)^2-K>=d^2/2. From (1),
    q0 <= Q*m/d <= Q,     Q=8(B+2)(B+1)^2.
If m<=d-Q-B-4, then s<=d-B-4. In this case
    m+s(D+1) <= d+(d-B-4)(d+B+2)
              =d^2-d-(B+4)(B+2)<N.
The baseline branch applies. If G is nonregular then 1<=s<=d-1;
(4) forces m>=s(d-s)>=d-1, a contradiction. Therefore every nonregular
witness satisfies
    m>d-8(B+2)(B+1)^2-B-4.                       (8)
This controls multiplicity of every single leave-degree value, regardless
of the maximum magnitude or range of exceptional leave degrees. In
particular for any fixed near-Ramsey offset, every nonregular witness
has at least d-O_B(1) exceptions to a constant leave degree.

A stability dichotomy follows. Fix epsilon in (0,1) and assume
m<=(2-epsilon)d. For d sufficiently large depending on B and epsilon,
(1) gives q0=O_B(1) and s<=m+O_B(1).
In the baseline branch p>=s/2 and q<=s/2, so d-q>=epsilon d/4
for sufficiently large d. Inequality (3) with m+s=O(d),
d-q+p-1=O(d) yields p=O_(B,epsilon)(1), hence s=O_(B,epsilon)(1).
By (4) and m<=(2-epsilon)d, s>=2 is then impossible for sufficiently
large d. Thus every nonregular witness in the baseline branch has
exactly one exceptional original degree, with m=D0+1 by (5).

In the cover branch (6) gives s>=d-O_B(1). At the sharp leading threshold
m=d+O(1), we obtain s=d+O_B(1). Equation (7) then gives w=O_B(1);
E<=sD-|U0|=O_B(d), so all but O_B(d) vertices of U0 have exactly one
neighbor in S. In particular, near-minimal leave-exception support
forces either one exceptional original degree vertex, or an almost
two-degree graph with a minority of d+O_B(1) vertices almost perfectly
covering the majority by their original neighborhoods. The constants
in this last conclusion may also depend on the bounded additive
error in m=d+O(1).

## 3. Sharp genuine controls

For q=2^a use the standard projective polarity graph over F_q:
projective points in F_q^3, distinct vertices adjacent when orthogonal
under the dot product, with loops deleted. Distinct points have exactly
one common orthogonal point before loop deletion, so the hollow graph
is C4-free. The absolute points satisfy (x+y+z)^2=0, forming the
projective line H of q+1 points. Each has degree q and no neighbor
in H (restriction of the form to H is nondegenerate alternating,
so its orthogonal line in H is itself). Every nonabsolute point
has degree q+1. The pole (1,1,1) of H is nonabsolute and has all
q+1 absolute points as neighbors; every other nonabsolute point
has exactly one absolute neighbor. By the two-step row identity,
the leave degree is q on H, q+1 on the pole, and 1 elsewhere.
For q>=4 the majority leave value is 1 on q^2-1 vertices, and
m=q+2=d+2. The cover branch has s=q+1 and w=0. Thus the leading
coefficient one in (8) is optimal in the full near-Ramsey band.
These are not counterexamples to the requested fixed-offset theorem.

Exact Python regression (two byte-identical runs): 194 nonempty
C4-free graph atlas records and 5 even-field polarity graphs, 17
irregular min-degree>=2 controls, 12 positive majority budgets,
41 pure-sign budgets, 3 baseline cases, 1 exact single exception,
38 cover cases including 22 positive wrong-gap counts, and 6
finite threshold checks. q=2,4,8,16,32; largest N=1057.
Audit source SHA256 40c700b553af6200fed86157f6070aa2306deb93ac81453e09c68098887b0db2,
result SHA256 362ed3cfff43c7719134096b6c1e37ce455468e29f34fde62f6285038ee73bb6.
Source and JSON are conversation attachments unless separately archived.

The new support inequalities and stability result are mathematical
proofs. Four scalar Lean auxiliaries in regular/LeaveSupportRigidity.lean
have been requested for pinned checking, not asserted accepted until
actual kernel receipt. The proof does not rule out arbitrary highly
irregular leaves, regular witnesses, or universal forbidden orders
for each fixed Ramsey offset. W103 rounded-cut attribution preserved.
