# Triangle-incidence kernel: weighted rank obstruction and localization

G26 / W9061569, based on e55a6f733c42d7bc357f40997fa847d7b96025df. This is an original-graph incidence argument, not a spectral reflection or fixed-factor assumption. W103's reduction and rounded-cut attribution are unchanged. The elementary matching/entropy method is the classical two-query linear locally decodable code method (e.g. Dvir, Linear Locally Decodable Codes, LDC2.pdf; Gopi/Rao lecture 14, 2019); no claim of novelty for that method. The application and weighted graph ledger below are the research milestone. No unrestricted Ramsey root proof.

## 1. Exact weighted rank theorem over every field

Let G be a finite simple C4-free graph on N vertices, of minimum degree at least d>0. Every edge is in at most one triangle. Let t_v be the number of triangles through v, b_v=deg(v)-2t_v the number of incident edges in no triangle, and M=|{v:t_v>0}|. Let B be the vertex-by-triangle 0-1 incidence matrix and let C=ker(B^T) over an arbitrary field F; write k=dim C. For M=0 take M log_2 M=M log_2(2M)=0. Define
    H_F(M)=M log_2 M if char F=2, and M log_2(2M) otherwise.
For any linearly independent collection J of coordinate evaluations ev_v in C*, we prove
    2 sum_{v in J} t_v <= H_F(M).                         (1)
In particular, for any T>0 the dimension of the span of {ev_v:t_v>=T} is at most H_F(M)/(2T). For a basis J of C*,
    d k <= H_F(M)+sum_{v in J} b_v <= H_F(M)+sum_v b_v.   (2)
A maximum-weight independent set J, obtained by the usual matroid greedy order, can retain the individual triangle weights rather than just the total nontriangle degree. In particular the sum of the k smallest triangle degrees cannot exceed H_F(M)/2.

Proof: the evaluations span C* because the only vector annihilated by every evaluation is zero. Extend the selected independent evaluations to a basis and identify their coordinates with distinct unit vectors. Each vertex gets the coordinate vector a_v of its evaluation. Each actual triangle gives a_u+a_v+a_w=0. For each v in J, every triangle through v supplies an edge between its other two vertices, colored by v. Those edges are a matching for each color, since two different triangles through v cannot share any other vertex. All partners belong to the M triangle-active vertices.

In characteristic two, partner labels differ by exactly the selected basis unit, so every colored edge changes exactly its own coordinate and no other. In other characteristics take the bipartite double cover on two copies of the active vertices, labeling the plus copy by a_u and minus copy by -a_u. A partner pair {u,w} for v gives u+--w- and w+--u-. Their label differences are -a_v and -a_v, respectively. The edges again change only the relevant coordinate, and each color is a matching. Distinct vertices may have identical labels: do not assume injectivity.

General matching entropy lemma: let a finite labeled set W have an edge family E, where each edge changes exactly one label coordinate (its color), and each color is a matching. Then 2|E| <= |W| log_2 |W|. If E is empty it is immediate. Otherwise split W into the vertices with a selected value of the coordinate of one edge and its complement. Only that color can cross, hence at most min(n0,n1) edges cross. Both induced edge families are strictly smaller than E. Induct on |E| and use
    n0 log_2 n0+n1 log_2 n1+2 min(n0,n1) <= (n0+n1) log_2(n0+n1).
For a<=b positive, a log((a+b)/a)>=a log 2, and b log(1+a/b)>=a log 2 by concavity of log on [1,2]. Zero parts cause no problem. This proof works for arbitrary label alphabets, repeated labels, and finite sets of indexed edges. Applying to the M vertices or the 2M double cover proves (1). Summing d<=2t_v+b_v over the chosen basis gives (2). Nothing here assumes spectral integrality, regularity, large triangle density, or a particular leave family.

In the Ramsey band N=(d+j)^2+floor((d+j)/2)+eta for fixed j, eta=0,1, use alpha=(sum deg(v))/N-d and rho=tr(A^3)/(Nd)=2 sum t_v/(Nd). Then
    k/N <= 1-rho + [H_F(M)/N+alpha]/d.                    (3)
The degree bound deg(v)(d-1)<=N-1 gives alpha=O_j(1). Consequently at every fixed offset, limsup k/N <= 1-liminf rho. At nearest bands, a sequence approaching the opposed-reflection 9/20 boundary has rho->1 by the preceding graph theorem, hence rank_F B=N-o(N) simultaneously over arbitrary fields (the error log_2(2N)/d is field-uniform). This is a new necessary structural condition, not an assertion that all graphs have small nullity. Conversely a positive limiting nullity fraction forces a corresponding triangle-free incidence density and can be inserted in the prior triangle-sensitive opposed-reflection bound. In the exactly triangle-saturated case, k <= H_F(M)/d = O(d log d) at all fixed offsets.

## 2. Support incidence and small-code localization in characteristic two

For any field and nonzero x in C, let S=supp x. Every triangle through a vertex in S must contain another vertex of S, and the partner choices are disjoint. Thus deg_{G[S]}(v)>=t_v for v in S. The C4-free common-pair count gives
    sum_{v in S} t_v(t_v-1) <= |S|(|S|-1).                (4)
In particular, if every support vertex has t_v>=T>=1, then |S|>=T(T-1)+1. The same inequality holds for the union U of the supports of any subspace of C: for each v in U choose a word nonzero at v and use its triangle partners in U.

Now specialize to F2. For a codeword with support S, every triangle meets S in zero or two vertices. Consequently
    2e_G(S)=sum_{v in S} t_v+2e_0(S),
where e_0(S) counts edges in no triangle lying inside S. In particular, with bars denoting averages over nonempty S,
    |2(2e_G(S)/|S|)-bar g_S| <= bar b_S.                 (5)
Here g_v=deg(v), since 0<=2 e_0(S)<=sum_{v in S} b_v.

Let A be the adjacency matrix, L the leave adjacency (off-diagonal one iff no common neighbor), D=max g_v, K=N-1-d(d-1), R=D-d, and B0=sqrt(D-1+K). The exact identity A^2=J+diag(g-1)-L and max leave degree <=K give ||Ay||<=B0||y|| whenever y perpendicular to the all-ones vector. For p=|S|/N, y=1_S-p1, r=bar g_S-d, alpha=bar g-d, the exact centered expansion gives
    2e_G(S)/|S|=d p+2p r-p alpha+z, |z|<=B0(1-p).
Combining with (5), 0<=r,alpha<=R, |4p-1|<=3, gives
    d |2p-1| <= bar b_S+5R+2B0.
Write delta=sum b_v/(Nd)=1-rho+alpha/d and eps=(5R+2B0)/d. Uniformly over the binary code, including the zero word,
    p |2p-1| <= delta+eps = Delta.                        (6)
In all fixed Ramsey bands R=O_j(1) and B0=O_j(sqrt d), so eps=O_j(d^-1/2).

For a particularly simple explicit finite consequence take Delta<=1/16. From (6), split p<=1/4, 1/4<p<=1/2, p>=1/2:
    p<=2Delta, or 1/2-2Delta<=p<=1/2+Delta.               (7)
For p<=1/4, use p(1-2p)>=p/2. On the middle interval use p(1-2p)>=(1-2p)/4. On the upper interval use p(2p-1)>=(2p-1)/2. The small words form a linear subspace C_small: the support of the sum of two small binary words has density <=4Delta, strictly below the large lower bound, so must be small. Let U be the union of supports of C_small. Every nonzero coordinate functional on a binary subspace takes value one on exactly half its words. Averaging the weights of C_small yields |U|<=4Delta N. Any word supported in U is itself small (its weight is below the large lower bound), so C_small consists exactly of the words supported in U.

Apply (4) to U and Cauchy-Schwarz to m=average_{v in U} t_v (when U nonempty): m^2<=|U|-1+m, hence m<=sqrt(|U|)+1/2. This proves the incidence debit
    |U|(d-2 sqrt(|U|)-1) <= sum_v b_v = delta Nd.         (8)
When delta->0 at a fixed band, U=o(N), sqrt(|U|)=o(d), and therefore |U| <= (1+o(1)) delta N. Every small word is localized in this union of triangle-sparse coordinates, with average triangle degree o(d).

Furthermore, let H={v:t_v>=d/4}. Its complement has at most 2delta N vertices, by b_v>=d-2t_v. For Delta<=1/16, any codeword vanishing on H is small, since its support density <=2delta<=2Delta. The projection of C to H has rank <=2H_F2(M)/d by (1). Hence
    dim(C/C_small) <= 2 M log_2 M / d.                   (9)
This quotient bound holds in the finite Delta<=1/16 regime, without needing an assumption that all vertices are triangle-rich. For rho->1 all but O(d log d) independent kernel vectors are therefore in the small localized subspace, while every nonzero quotient representative has weight (1/2+o(1))N. If all triangle degrees are >=epsilon_0 d for a fixed positive epsilon_0, (4) makes C_small zero for sufficiently large d. In the exact triangle-saturated case, every nonzero codeword support is also connected in the triangle-edge graph: each component is a codeword since each triangle meeting S contains exactly two vertices in S and they are joined by a triangle edge; two nonempty components would each have density at least 1/2-o(1), and their union would violate (7). This last connectivity assertion is asymptotic.

## 3. Connection and limits

The theorem uses actual triangle incidence and edge-disjointness, not an abstract proposed leave or a spectral profile. It gives a field-uniform finite rank obstruction and a binary code support decomposition in the high-triangle regime. It does not prove that a hypothetical near-band graph must have large triangle-incidence nullity. For example, the orthogonal polarity graphs at orders p^2+p+1 have high triangle density and small active nullity; these are genuine controls outside the nearest forbidden bands. The line graphs of the Petersen and Heawood graphs are genuine C4-free, 4-regular triangle-saturated controls with nonzero kernel. The statement remains consistent with them.

The auxiliary Lean modules formalize the matching capacity and arithmetic implications. The linear-algebra basis extraction, graph incidence transfer and asymptotic Ramsey implication are mathematical proofs, not an end-to-end formal proof of the prize root. Exact audits use finite-field Gaussian elimination and BigInt entropy comparisons, not floating point eigensolvers. No novelty claim beyond the new internal research direction; classical matching method credited above.
