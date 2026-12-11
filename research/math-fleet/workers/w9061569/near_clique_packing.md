# Near-maximal leave-clique packing, degree-surplus capacity, and a midband residue obstruction

Independent extension of the G23 actual-graph program after two_cell_square.md. This is not the canonical Ramsey theorem or a universal forbidden-order result. W103 rounded cuts and W18 centered estimate retain their attribution. No use of the unverified adjacent BipartiteLeaveDefect source.

Let G be a simple finite C4-free graph on N vertices of minimum degree d>=2. The leave L has an edge precisely when distinct vertices have no common original neighbor. Write s_v=deg_G(v)-d>=0. For a set X, let e_X count unordered nonleave pairs in X, equivalently the pairs with exactly one common neighbor. Put c_z=|N_G(z) intersect X|, H_X=number of c_z=0, and R_X=sum_{c_z>0} (c_z-1)(c_z-2)/2. All are nonnegative integers. Since two vertices have at most one common neighbor,
sum_z c_z = d|X|+sum_{v in X}s_v and sum_z binom(c_z,2)=e_X.
The pointwise identity c-binomial(c,2)+(c-1)(c-2)/2=1 for positive c, and zero for c=0 (with the last term omitted), gives
    N = d|X|+sum_{v in X}s_v-e_X+R_X+H_X.                 (1)
In particular a t-set with e_X<=E and N=dt+h has total original degree surplus <=h+E.

## Exact two-set overlap ledger
Let T,U be different t-sets, I=T intersect U, A=T minus U, B=U minus T, q=|A|=|B|>=1. Put X=T union U. By partitioning unordered pairs,
    e_X=e_T+e_U-e_I+q^2-e_L(A,B).
Substitute in (1):
    h+e_T+e_U =
       q(d-q)+sum_{v in X}s_v+e_I+e_L(A,B)+R_X+H_X,       (2)
where h=N-dt. This identity includes all degree surplus, intersection defect, cross-leave pairs, higher collision excess and uncovered middle vertices. In particular q(d-q)<=h+e_T+e_U. If 1<=q<=d-1, then q(d-q)>=d-1 by (q-1)(d-1-q)>=0. Therefore whenever h+2E<d-1, any two different t-sets each having at most E nonleave pairs satisfy q>=d, i.e. |T intersect U|<=t-d. This holds for irregular as well as regular graphs, with no assumption on equitable partitions or leave components.

For t=d, these almost-cliques are pairwise disjoint; for t=d+a with a fixed nonnegative integer, intersection is at most a. Unlike an exact clique result, the bound allows defects E linear in d in the parameter window below.

## Degree-sensitive incidence cap
Set t=floor(N/d)=d+a with a>=0, h=N-dt. Let F be any family of distinct t-sets each with e_T<=E. Define b_v=number of members containing v, C=binom(a+2,2)*max(a-1,0). Suppose
    d-h > (a+2)E+C+a+1.                                 (3)
This implies h+2E<d-1, and hence the intersection bound. The exact leave-degree identity is
    ell_v=d(a+1-s_v)+h+s_v-1-sum_{w in N_G(v)}s_w.         (4)
The nonnegativity of ell_v and d-h>a+1 imply s_v<=a+1: if s_v>=a+2 the right side is at most h+a+1-d<0.

For any b selected distinct members containing v, each supplies at least t-1-E leave neighbors of v; the intersection of the neighbor subsets from any two such members is at most c=max(a-1,0). The elementary union bound (pointwise 1_{r>0}>=r-binom(r,2)) gives
    b(t-1-E)-binom(b,2)c <= ell_v.                       (5)
If b_v+s_v>=a+2, choose exactly b=a+2-s_v>=1 of the members. Since b<=a+2, combining (4),(5) gives
    d-h <= b E + binom(b,2)c + a+1 - b a
         <= (a+2)E+C+a+1,
contradicting (3). Thus
    b_v+s_v <= a+1                                      (6)
for EVERY vertex, not just low original degree or a specified core. Equation (5) with b=b_v also gives the exact neighbor-surplus bound
    sum_{w in N_G(v)}s_w <=
      d(a+1-s_v-b_v)+h+s_v-1-b_v(a-1-E)+binom(b_v,2)c.
At saturation b_v+s_v=a+1 the coefficient of d vanishes.

Summing (6) with M=|F| yields
    Mt+sum_v s_v <= (a+1)N.
In particular D=(a+1)N-Mt=sum_v(a+1-b_v)>=0 and
    D >= ((a+1)N mod t),    D >= sum_v s_v.               (7)
If the residue is R>0, at least ceil(R/(a+1)) vertices must have b_v<a+1. This is a global deficit in membership, not merely a bound on the overlap of a particular pair.

## Fixed-offset midband application
Let N=m^2+floor(m/2)+eta, eta in {0,1}, and suppose d=m-j for fixed j>=0. For sufficiently large m, t=floor(N/d)=m+j, a=2j, h=j^2+floor(m/2)+eta. Every fixed bounded-offset Ramsey minimum-degree witness at these orders has such j in a bounded interval: d<=m by d(d-1)<=N-1, and the minimum-degree assumption gives d>=m-O(1). For all sufficiently large m uniformly over bounded j, (3) holds even with E=floor(d/(4(a+2))). Thus each almost-clique may have a linear number of missing leave edges, and still the membership bound applies.

Exact arithmetic gives
    (a+1)h = j t + R,
    R = floor(m/2)+2j^3+(2j+1)eta-j(m mod 2).
For sufficiently large m, 0<R<t and R=m/2+O_j(1). Since N=dt+h, R is precisely the residue in (7). Consequently no leave at these orders admits a family of such t-sets with every vertex in at least a+1 members. In fact at least R/(a+1) vertices fail that saturation, and any positive original-degree surplus lowers their possible incidence individually. This excludes the saturated nearly-maximal-clique cover profiles at the actual fixed-offset Ramsey scale, not arbitrary graphs, nor all irregular or all regular leaves.

## Exact controls and audit
A cubic C4-free graph on 10 vertices has edges
(0,4),(0,5),(0,8),(1,3),(1,6),(1,7),(2,4),(2,7),(2,9),(3,6),(3,9),(4,7),(5,6),(5,8),(8,9).
Its leave has exactly the three size-three cliques {0,3,4},{1,7,8},{2,5,6}; vertex 9 is uncovered. Here d=t=3,a=0,h=1,E=0 and D=R=1, so the residue deficit is sharp on a genuine graph. Large controls use GF(2^r), q field elements, q-b nonzero labels x, vertices (x,y), adjacency y+w=xz. Every vertex has degree q-b; the graph is hollow because x is nonzero and characteristic two; two distinct vertices have at most one common neighbor by the unique solution for the middle label, or no common neighbor within the same label. Each q-vertex label cell is a leave clique. N=q(q-b), t=q, a=b and h=0. These are actual graph controls, not prescribed Gram matrices.

The local Python audit ran twice with byte-identical output: 194 nonempty C4-free atlas graphs, 14 field graphs, one cubic sharp residue control, 215244 exact pair ledgers, 188168 overlapping pairs, 109448 positive higher collisions, 171264 positive cross-leave counts, 182263 nonclique pairs, 483 strict pair-margin checks, 25 nonempty family profiles, 43798 membership checks, 9 saturated checks, 28472 positive defect-budget memberships, 360 midband residue identities and 69 positive midband residue checks. The large family controls use the designated label-cell cliques, not exhaustive enumeration of every large almost-clique. No positive degree-surplus membership occurred in the family-cap controls; the exact two-set identity was tested on arbitrary irregular atlas graphs. The large cases range through q=64; the main graph theorem is mathematical. Audit source SHA256 ddea8961b5120e4e209235484fd0c2ae4263adc92aa262ba1f026bdecc1bdcd9; output SHA256 75038295126934863eaec1feb914523212808c81eedf7d908573fe089078257e. Local Git blobs 169ba392e58ccb71905b3cfd6faf428f3793cebe and 5906e2298b7520a5b194d62f4b5b799ad13f23e3. Audit attachments available in the run.

## Lean
Seven auxiliary declarations in regular/NearCliquePacking.lean cover the pointwise and finite-sum union inequalities, the overlap threshold, maximum surplus cap, membership arithmetic, exact midband residue identity, and integer residue deficit. Initial strict run 48865116102 failed due to a shadowed binder named h in the overlap statement; other six declarations reported axioms. Repaired without changing the mathematical statement in commit 4509a6eeca945650ecd7b3f0262bcf383039a83d. Actual repaired run 48865596421, job 150267894631, succeeded: all seven declarations kernel-accepted, exit code zero, only Classical.choice, Quot.sound, propext. Source commit 4509a6eeca945650ecd7b3f0262bcf383039a83d; blob b37c1bbfa42a283eab64d0d95daa519796cf11a5; SHA256 e57696ec82986176e6b4938ab407c21939c3eafd97870262606faeebc53dae35. Pinned formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Lean 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The immutable and current source bytes match. Actual compiler receipts, command and all ten G16 historical revalidations archived at 74355df71100b7524a4f5de73ea053d9926595a1. Both audit Git blobs independently match local source and results, committed at 0ce13b809610d37287d31a8d49f17204648bca79 and 82552b29abe58efb039b04b476c7a533582b6139. The full graph-level extraction is not yet formalized.
