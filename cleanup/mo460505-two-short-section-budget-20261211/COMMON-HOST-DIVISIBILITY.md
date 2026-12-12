# Common-host weight 21: 3-divisible defect multisets and short-length rigidity

Conditional continuation of DIVISIBLE-DEFICITS.md at 28268508d7a51965298e3f0f9afb1fcbaa8ae1de, using W102's regular ternary translation model for MO 460505. Original geometry and constructive ownership remain W102's and earlier contributors'. This is not an unrestricted root result.

Assume a two-space R of weight 21, with internal short weights a<=b and a+b=21. The preceding exclusion forces a common host. Thus (a,b)=(9,12) or (10,11), exclusive host counts 3a,3b, and one common chart. Let q be the number of mixed quotient charts in PG(4,3); 81<=q<=87 and q<=9a. Let n_s,n_t count pure charts of the two labels, and U neither-labelled charts. Then n_s+n_t+q+U=120. Define W(C) as the sum of the exterior short weights of chart C and M(C) as the indicator of mixed charts. At mixed charts W(C)>=1, so e(C)=W(C)-M(C) is everywhere a nonnegative integer, with total E=87-q.

For a pure chart of label i, let m_i(C) be the number (1,2,3) of exclusive labelled lines there and let g_i(C)=3-m_i(C); extend g_i by zero outside the pure charts of that label. Let l_i(C) count exclusive labelled lines at every chart (one at mixed charts, m_i at pure charts, zero otherwise). Define
    f_i(C)=e(C)+g_i(C)=W(C)-l_i(C)+3*1_{C pure of label i}.
The defect totals are
    D_s=3*n_s-12*a+q, D_t=3*n_t-12*b+q,
    F_s=sum f_s=3*n_s-12*a+87, F_t=3*n_t-12*b+87.
These are nonnegative; F_i is divisible by three.

**Divisibility theorem.** Both f_s and f_t are 3-divisible nonnegative integer multisets: their mass outside every projective hyperplane is a multiple of three. Indeed the inverse image of a quotient hyperplane J is a vector six-space. Counting all original host incidences inside it gives 364+3*(21+sum_{C in J}W(C))=436+9h, with h the number of hosts contained in that six-space, since all other hosts intersect it in a vector two-space. Hence sum_{C in J}W(C) is divisible by three, as is its complement (total W(C)=87). Each exclusive host projects to a line, with zero or three points outside J, so the outside sum of l_i is divisible by three. The displayed identity for f_i proves the assertion.

## Small mass rigidity

Lemma: a 3-divisible nonnegative integer multiset of projective points over F3, of total length 0, 3 or 6, has every point multiplicity divisible by three.

Proof: choose one nonzero vector representing each projective point and repeat its column according to the multiplicity. The matrix generates a ternary linear code of length N, in which every codeword has weight divisible by three (the zero functional produces the zero word). Therefore its standard self-dot-product vanishes in F3, since every nonzero coordinate has square one. Polarization, using that 2 is invertible, shows that the code is self-orthogonal, so its dimension r is at most floor(N/2). If N=6 and r=3, choose three independent columns and permute coordinates to put a generator into systematic form [I_3 | A]. Self-orthogonality implies AA^T=-I_3. Determinants give det(A)^2=-1=2 in F3, impossible. Thus for all three lengths r<=2. In rank one the single multiplicity equals N. In rank two, any point of the projective support span is the kernel of a functional on that span; extend the functional to the ambient space. The mass outside its kernel and the total mass are divisible by three, hence the multiplicity at the point is divisible by three. Rank zero is empty. This proves the lemma.

## Consequences for common-host profiles

If F_i<=6, the lemma forces e(C)+g_i(C) divisible by three at every chart, including charts outside the pure support. On a pure chart of that label with one exclusive line (g_i=2) at least one residual weight is necessary; with two lines (g_i=1) at least two are necessary. Writing x_i,y_i for the counts of one-line and two-line pure charts, respectively,
    D_i=2*x_i+y_i,
    F_i<=6 => x_i+2*y_i<=E.
If both F_s,F_t<=6, their pure supports are disjoint, so at any chart with g_s>0, f_t=e is divisible by three and f_s=e+g_s is not, contradiction. Similarly for g_t. Thus D_s=D_t=0 and e is pointwise divisible by three. In particular q is a multiple of three.

If (a,b)=(9,12), q=81 and the smaller label has exactly 27 exclusive hosts, each meeting three mixed charts. Its remaining chart cannot contain a short on its labelled line. There are no unlabelled shorts (q=81+R0), so every s-pure chart has no short at all: any short there must be on an s-labelled line, since no t label or common host meets the chart. Consequently e=0 on the s-pure support and F_s<=6 implies D_s=0.

For q=87 the weights are (10,11), E=0 and both defect functions g_i are divisible multisets. A positive D_i must be at least nine: if at most six, the lemma makes every g_i divisible by three, impossible since each g_i<=2. Hence
    n_s=11 or n_s>=14,
    n_t=15 or n_t>=18.
For q=86, E=1 and F_s,F_t are positive multiples of three. If F_i=6 then D_i=5, impossible by x_i+2*y_i<=1. If F_i=3 then D_i=2, so the single residual unit lies on a one-line pure chart of label i. At most one label has F_i<=6.

## Exact arithmetic regression

The companion common-host-divisibility.mjs enumerates all 336 quadruples (a,q,n_s,n_t) satisfying the earlier chart capacity relaxation (with U determined), then all one-line and two-line count splits for the new necessary constraints. It retains 293 profiles and excludes 43; for q=87 only 14 of 36 remain, and for q=86 only 16 of 28 remain. It also checks all 105 rank-two multiplicity profiles of length 0,3,6 (15 divisible), and all 1,728 triples of possible norm-two rows for the impossible systematic rank-three self-dual generator. These are arithmetic profiles, not actual geometries. The determinant argument above is uniform and does not depend on the finite checks.

The common-host case remains open and the two-space bound remains 21. No constructive reservation or submission was changed. Independent owner review of the written geometry is required. The companion Lean module (when checked) formalizes only arithmetic consequences, not the divisibility and linear-code arguments.
