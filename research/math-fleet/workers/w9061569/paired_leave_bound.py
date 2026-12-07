#!/usr/bin/env python3
"""An unconditional constraint on odd endpoints of isolated leave edges.

Let G be a finite simple C4-free graph on N vertices with adjacency A and
degrees g. The leave E joins distinct vertices having zero common neighbors.
Let p count its isolated two-vertex components whose endpoints both have
odd original degree. If p>=2, all 2p endpoints have one common original
degree D, and
    4p² <= N(D-3) + 2p(N-D²+D+2).                                (1)

Proof. For any v, the induced graph on N_G(v) is a matching plus isolated
vertices: a length-two path there makes a four-cycle with v. If g_v is odd,
one neighbor is unmatched. That neighbor has codegree zero with v, so
deg_E(v)>=1, and if deg_E(v)=1 its unique leave neighbor is an original
neighbor. In particular each counted E-pair is an original edge.

From A²=J+diag(g-1)-E, its commutator with A gives entrywise
    (AE-EA)_ij=(g_i-g_j)(1-A_ij).
This general identity was already kernel-checked by math-work worker W18
(a0088ed29d4370d0b2885feef83fa4ae3257f398). For distinct counted pairs
(a,b) and (x,y), reduce the entries at (a,x),(a,y) modulo two. The degrees
are odd, so A_ay=A_bx and A_ax=A_by as zero-one entries. Either matching
of two cross edges would complete a four-cycle with ab and xy. Consequently
all cross entries vanish. The same commutator over the integers at each
cross pair now gives equality of all four endpoint degrees. For p>=2
this proves the common-degree assertion and there are no original edges
between different pairs.

For each pair remove its endpoints from the union of their neighborhoods,
giving a set X_i of 2(D-1) outside vertices. The two neighborhoods have
no intersection, by the definition of E. Every two distinct sets X_i,X_j
intersect in exactly four vertices. Each of the two-by-two choices of one
endpoint per pair has a unique common neighbor, necessarily outside the
2p endpoints, and these four witnesses are distinct because no vertex can
neighbor both endpoints of a counted pair. For an outside vertex v let h_v
count sets X_i containing it. Then sum h=2p(D-1), sum h(h-1)=4p(p-1).
Cauchy-Schwarz on N-2p outside vertices gives
    (2p(D-1))² <= (N-2p)(2p(D-1)+4p(p-1)),
which expands to (1).

Ramsey-scale consequence. Fix a real c and let d tend to infinity with
minimum degree at least d and N=d²+(2c+1)d+O(1), allowing arbitrary degrees
above the minimum. Counting distinct endpoints of two-step paths from a
vertex bounds each degree by (N-1)/(d-1), so D=d+O_c(1). In (1),
N-D²+D+2=O_c(d) and N(D-3)=(1+o(1))d³. Solving the quadratic gives
    p <= (1/2+o(1))*d^(3/2).
The cases p<=1 obey the same asymptotic bound directly. This restricts
actual C4-free witnesses throughout the fixed-c root range but does not
rule out a witness having fewer such pairs.

Shifted-order application, without a parity assumption. Let q,t be even
integers, t>=2, q>t²(t+1), N=q²+q+1-t. Initially suppose G has only
degrees q (class C of size c) and q+1 (class O). Set x_v=|N_G(v)∩C|,
z_v=x_v on C, and z_v=x_v-(t+1) on O. As in the local two-step count,
    l_v=deg_E(v)=q*1_C(v)-t+x_v.
On O the original degree q+1 is odd, so l_v>=1 by the matching argument
above. Hence z_v>=0 everywhere, regardless of leave-degree parities.
The sum S=(q+t+1)c-(t+1)N is nonnegative. As
N=(q+t+1)(q-t)+t²+1, and handshaking forces c odd, it follows that
    c >= c0=(t+1)(q-t)+1.
Suppose equality. Then S=q-t²(t+1)>0 and set D_t=t(t-1)(t+2),
U=(D_t-4)S. Write e_O,e_C for the internal leave edge counts in O,C
and T=sum_C z. The total leave degree difference on C,O gives
2(e_C-e_O)=t(N-2c)+2T. Counting covered pairs in C by unique common
neighbors gives 2e_C=c(c-1)-sum_v x_v(x_v-1). Together these imply
    2e_O=F+2tT-sum z²,
    F=c(c-1)-(2t+1)S-t(t+1)(N-c)-t(N-2c).
At c=c0, direct substitution gives F-S²=D_t*S. Since sum z²<=S² and
T>=0, we have 2e_O>=D_t*S. On the other hand, any O-O leave edge either
touches a positive z, or is an isolated leave pair of the counted kind:
an ordinary vertex with z=0 has leave degree one. The sum of all positive
ordinary leave degrees is <=2S since 1+z<=2z for positive integers.
Therefore e_O<=2S+p, giving 2p>=U. Here q is even so S>=2 and t>=2 gives
U>=8; in particular (1) applies, with D=q+1. It gives
(2p)²+(t-3)(2p)<=(q-2)N. The left polynomial is increasing for 2p>=U>=8,
including t=2. We conclude the exact necessary condition
    U²+(t-3)U <= (q-2)N at c=c0.                                (2)

When t>=4, any C4-free graph of minimum degree at least q at this N
automatically has maximum degree <=q+1, since (N-1)/(q-1)<q+2. Thus,
for every such graph, when (2) fails one has c>=c0+2 and consequently
    |E(G)| <= q(q+1)²/2-tq+t²/2-1.
Indeed the edge count is ((q+1)N-c)/2. The earlier scalar condition alone
gives the same expression without subtracting one. In particular (2) fails
eventually for even q,t tending along any sequence with t³=o(q) and
liminf t³/sqrt(q)>1. In that case S~q, U~t³*q and (q-2)N~q³.
The edge improvement excludes one degree histogram under a minimum-degree
hypothesis. It leaves other histograms available and the full unrestricted
Erdős 552(ii) Ramsey statement open. For general edge bounds in this order
regime, see Ma and Yang, https://doi.org/10.1112/blms.12810 .

Finite audit. The 22-vertex positive control comes from Brendan McKay's
published extremal graphs without C4, file c4_n22e52.s6. The replay checks
the actual labelled graph and both pair-incidence moments. The larger
unrestricted census quoted separately includes all graph6-family records
shipped in the public c4_all.tar.gz dataset (some large orders are only
lower bounds); no classification of all C4-free graphs is inferred.
https://users.cecs.anu.edu.au/~bdm/data/extremal.html
https://users.cecs.anu.edu.au/~bdm/data/extremal/c4_n22e52.s6
"""

from itertools import combinations
import json


def decode_record(data):
    n = ord(data[1])-63
    width = (n-1).bit_length()
    rows = [0]*n
    bits = ''.join(format(ord(c)-63,'06b') for c in data[2:])
    v = 0
    for pos in range(0,len(bits)-width,width+1):
        v += int(bits[pos])
        x = int(bits[pos+1:pos+width+1],2)
        if max(v,x)>=n:
            break
        if x>v:
            v=x
        else:
            assert x<v and not(rows[x]>>v&1)
            rows[x] |= 1<<v
            rows[v] |= 1<<x
    return rows


def check(rows):
    n=len(rows)
    l=[0]*n
    degree=[v.bit_count() for v in rows]
    for i,j in combinations(range(n),2):
        codegree=(rows[i]&rows[j]).bit_count()
        assert codegree<=1
        if not codegree:
            l[i]|=1<<j
            l[j]|=1<<i
    for i,g in enumerate(degree):
        assert l[i].bit_count()>=g%2
        if g%2 and l[i].bit_count()==1:
            assert rows[i]&l[i]
    pairs=[(i,j) for i,j in combinations(range(n),2)
           if degree[i]%2 and degree[j]%2 and l[i]==1<<j and l[j]==1<<i]
    p=len(pairs)
    if p<=1:
        return pairs
    d=degree[pairs[0][0]]
    assert all(degree[i]==degree[j]==d for i,j in pairs)
    outside=[(rows[i]|rows[j])&~((1<<i)|(1<<j)) for i,j in pairs]
    assert all(s.bit_count()==2*(d-1) for s in outside)
    assert all((x&y).bit_count()==4 for x,y in combinations(outside,2))
    endpoints=sum((1<<i)+(1<<j) for i,j in pairs)
    assert all(not s&endpoints for s in outside)
    assert 4*p*p<=n*(d-3)+2*p*(n-d*d+d+2)
    return pairs


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without Python optimization')
    rows=decode_record(':U__@_bbC`CaD`EdFG_BgHIeFIaCJeKaLM_HMbGNcLOfKPQdMN`QRS')
    assert len(rows)==22 and sum(r.bit_count() for r in rows)==104
    pairs=check(rows)
    assert pairs==[(2,7),(4,6)]
    examples=[]
    for q,t in [(128,4)]+[(a**4,a) for a in (4,6,8,16,40)]:
        n=q*q+q+1-t
        c=(t+1)*(q-t)+1
        s=(q+t+1)*c-(t+1)*n
        f=c*(c-1)-(2*t+1)*s-t*(t+1)*(n-c)-t*(n-2*c)
        u=(t*(t-1)*(t+2)-4)*s
        assert s==q-t*t*(t+1)>0 and f-s*s==t*(t-1)*(t+2)*s
        assert ((q+1)*n-c)//2==q*(q+1)**2//2-t*q+t*t//2
        assert u*u+(t-3)*u>(q-2)*n
        if (q,t)==(128,4):
            assert (n,c,s,u,u*u+(t-3)*u,(q-2)*n)==(16509,621,48,3264,10656960,2080134)
        examples.append({'q':q,'t':t,'excluded_low_count':c})
    print(json.dumps({'n22_checked_pairs':pairs,'finite_exclusions':examples}))
