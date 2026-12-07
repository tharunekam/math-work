#!/usr/bin/env python3
"""Global degree/leave concentration, Erdős 552(ii), W9061569 G16.

Mathematical auxiliary theorem on actual C4-free graphs (not the root).
This generalizes the application of W18's centered adjacency estimate
(credited in paired_leave_mean.py) from private-pair endpoints to all
vertices, and yields an explicit obstruction to domination by small
leave degrees in irregular minimum-degree graphs.

Let N be the order, d>=2 a lower bound on the degrees g, mu their mean,
and l_v the number of distinct vertices having no common neighbor with
v. Write K=N-2-d(d-2). Then

 sum_v [l_v - (N-1-(mu-1)g_v)]^2 <= K sum_v (g_v-mu)^2.       (1)

Proof: by C4-freeness, A^2=J+diag(g-1)-L and
N-1-l_v=sum_{w~v}(g_w-1). With x=g-mu*1, sum x=0, the bracket
in (1) is -(Ax)_v. For any zero-sum x,
||Ax||^2=sum (g_v-1)x_v^2-2 sum_{uv in L}x_u x_v
<=sum (g_v-1+l_v)x_v^2 <=K||x||^2,
since l_v<=N-1-(d-1)g_v and (d-2)g_v>=(d-2)d.
This proves (1).

Distribution theorem. Fix real alpha>0, and let actual C4-free graphs
have minimum degree >=d, d tending to infinity, and
N=d^2+(alpha-1)d+O(1). The degree excesses j_v=g_v-d are bounded
nonnegative integers, since (d-1)g_v<=N-1. Let b=mu-d.
On any subsequence where the empirical excess fractions converge to
pi_j, let beta=sum_j j*pi_j be the limit of b. Then the empirical joint
law of (j_v,l_v/d) converges to the finite distribution assigning
mass pi_j to (j,alpha-j-beta). In particular

 pi_j>0 implies j+beta<=alpha,
 beta<=alpha/2,
 max{j:pi_j>0}<=alpha-beta.

Indeed (1) has right side O(d^3). Dividing by d^2 shows that for
every fixed epsilon>0 there are O_epsilon(d) vertices whose normalized
leave degree differs from alpha-j_v-b by more than epsilon: the
algebraic replacement differs uniformly by O(1/d) since j and b
are bounded and N has bounded additive error. As N~d^2, this exceptional
fraction tends to zero. Nonnegativity of l gives the first restriction;
averaging it gives the second. This uses the original graph, not a
relaxation to possible leave spectra or arbitrary Gram matrices.

Corollary (uniform low-leave mass bound away from integral resonance).
If alpha/2 is not an integer, put m=ceil(alpha/2), and fix
0<eta<min(1,alpha-2 floor(alpha/2)). Then

 limsup |{v:l_v<=eta*d}|/N <= (alpha-m)/m                 (2)

whenever alpha>=1 (if alpha<1, the same argument says there can be
no positive limiting low-leave fraction). At the genuine Ramsey
offset alpha=2c+2, all c>0 are allowed except integer c for this
corollary. For c=k-1/2 with positive integer k, alpha=2k+1,
any eta in (0,1) is valid; the bound is k/(k+1). In particular at
c=1/2 at least half the vertices asymptotically have leave degree
greater than eta*d, independently of the graph's regularity.

Proof: choose a subsequence achieving limsup and then a convergent
excess histogram, which exists by boundedness and finite-dimensional
compactness. Any positive limiting contribution from the small-leave
set must come from j with pi_j>0 and
0<=alpha-j-beta<=eta. Since eta<1 at most one integer j qualifies.
Moreover it must be the largest index with positive mass: any higher
index would contradict nonnegativity of its limiting leave degree.
Consequently beta<=j, so 2j>=alpha-eta>2 floor(alpha/2), giving j>=m.
Also beta<=alpha-j and beta>=j*pi_j, so
pi_j<=beta/j<=(alpha-j)/j<=(alpha-m)/m. If no index qualifies the
limsup is zero. This proves (2). In particular bounded-degree leave
components cannot cover all but o(N) vertices at these fixed offsets;
this applies to every small component, not only private pairs or C4s.

Limit: (2) does not exclude graphs with many high-leave-degree vertices;
it is not the full arbitrary-c Ramsey statement. No novelty or prize
credit is asserted. Exact finite regression below is not the proof.
"""
from itertools import combinations
import json

def audit():
    graphs=checks=0
    for n in range(3,7):
        pairs=list(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            a=[0]*n
            for i,(u,v) in enumerate(pairs):
                if mask>>i&1:
                    a[u]|=1<<v
                    a[v]|=1<<u
            g=[z.bit_count() for z in a]
            d=min(g)
            if d<2: continue
            l=[0]*n
            for u,v in pairs:
                x=(a[u]&a[v]).bit_count()
                if x>1: break
                if x==0: l[u]+=1; l[v]+=1
            else:
                graphs+=1
                s=sum(g)
                k=n-2-d*(d-2)
                x=[n*z-s for z in g]
                y=[n*(n-1-l[i])-(s-n)*g[i] for i in range(n)]
                assert y==[sum(x[j] for j in range(n) if a[i]>>j&1) for i in range(n)]
                assert sum(z*z for z in y)<=k*sum(z*z for z in x)
                for i in range(n):
                    assert g[i]-1+l[i]<=k
                    checks+=1
    return {"graphs":graphs,"pointwise_checks":checks,"passed":True}

if __name__=="__main__":
    print(json.dumps(audit(),sort_keys=True))
