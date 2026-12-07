#!/usr/bin/env python3
"""Parity-exception bounds at, and just below, projective-plane orders.

Theorem. Let q>=2 and t>=0 be even, N=q²+q+1-t, and let a simple C4-free
G on N vertices have c vertices C of degree q and all others O of degree q+1.
For the zero-common-neighbor leave E, put
    P={v : deg_E(v) and deg_G(v) have different parity}, k=|P|.
Then k is even. At t=0 and c=q+1, if q>5k+2 there is an ordinary vertex
adjacent in G to all but at most 2k+1 of C. Apart from that vertex the sum
of positive excesses defined below is at most 3k+1.

At t>=2 and q>t²(t+1), suppose c=(t+1)(q-t)+1. Write S=q-t²(t+1)>0 and
D=t(t-1)(t+2). The following finite inequality is necessary:
    (2D-3) S <= (4S+2q+7) k + 2 k².
Thus if k=0, this choice of c is impossible. In fact every such graph with
k=0 has c>=(t+1)(q-t)+3. For fixed t a sequence at that first specified c
and increasing q must have liminf k >= (D-3/2)/3. For increasing t with
t³=o(q), it satisfies k >= (1/3-o(1)) t³. This last statement follows by
dividing by S=(1-o(1))q when k=O(t³); for k/t³ unbounded the bound along
that subsequence is immediate.

Proof of the counting identities. Let A denote adjacency, g=A1 the degrees
and x_v the number of original neighbors in C. Every distinct pair has at
most one common neighbor, so
    M=A²=J+diag(g-1)-E,   l_v=deg_E(v)=q*1_C(v)-t+x_v.
Over F₂, M1=1_P since N is odd. Thus Eg=Mg=A 1_P: Jg vanishes by
handshaking and each entry of diag(g-1)g vanishes. Also k is even since
1ᵀM1=gᵀg=0 mod 2. The vector g modulo 2 indicates O.

Set z_v=x_v on C and z_v=x_v-(t+1) on O; put S=sum z=(q+t+1)c-(t+1)N.
Thus l=1+z on O, z>=-1 everywhere, and z is odd exactly on P. Write u for
the number of z=-1, h for the number of positive z, and T=sum_C z.
Then u<=k, sum of positive z=S+u, and 2h<=S+k because #positive coordinates
equal to one is at most k-u. Consequently sum z²<=(S+u)²+u.

Let e_C,e_O count leave edges within the two classes. Summing leave degrees
on C and O gives 2(e_C-e_O)=t(N-2c)+2T. Counting all covered C-pairs
by their unique common neighbor gives 2e_C=c(c-1)-sum x(x-1).
Substituting x=z+(t+1)*1_O gives the exact identity
    2e_O=F+2tT-sum z²,
    F=c(c-1)-(2t+1)S-t(t+1)(N-c)-t(N-2c).
Each z=0 ordinary has leave degree one. If that single neighbor lies in O,
the vertex has odd E-degree into O. From Eg=A1_P it must have a G-neighbor
in P. There are at most (q+1)k such vertices. Negative z give no ordinary
leave edges, while the sum of leave degrees of the positive ordinary
vertices is at most S+u+h. Hence
    2e_O <= S+u+h+(q+1)k.                          (1)

At t=0,c=q+1, we have S=q and F=q². Write m=max z, which is positive.
Then m(q+u)>=sum z²-u=q²-2e_O-u. Using (1), u<=k and 2h<=q+k,
    m >= [q²-qk-(3q+7k)/2]/(q+k).
This remains valid when the numerator is negative. It gives
    q-m <= 2k+3/2+(2k-2k²)/(q+k) <= 2k+3/2.
Thus q-m<=2k+1. If an attaining vertex were in C, its m original neighbors
in C would give at least m other positive units, so 2m<=q+u. This is
impossible when q>5k+2. The attaining ordinary vertex meets m+1 centers
and the remaining positive mass is q+u-m<=3k+1.

At t>=2 and the displayed c, substitution in the exact formulas gives
    F-S²=t(t-1)(t+2)S.
Since T>=0, the exact identity and sum z²<=(S+u)²+u give
2e_O>=DS-(2S+1)u-u². Combining this with (1), 2h<=S+k and u<=k proves
the claimed bound. When k=0 all z>=0, so (q+t+1)c>=(t+1)N. As
N=(q+t+1)(q-t)+t²+1, this forces c>=(t+1)(q-t)+1; the new inequality
excludes equality. The total number of odd-degree vertices N-c is even,
so c is odd and the next possible value is at least two higher.

Scope. This controls the two specified degree classes and a leave-parity
statistic. A general graph may have additional degree classes. Even in these
classes the number k is unrestricted unless a separate argument bounds it.
The result leaves the full Ramsey statement unresolved. At t=0 the known
Füredi extremal theorem for q>13 already forces a projective polarity graph
at this edge count. See the elementary parity completion and its references
in parity_plane_completion.py. At shifted orders, Ma and Yang's general
Theorem 1.3 bounds edges for sufficiently large t<=0.01q; the present
finite restriction concerns a specified degree/parity profile. No literature
priority or unrestricted extremal-number improvement is asserted.
    https://doi.org/10.1112/blms.12810

Small cases. McKay's published graph census lists just one unlabelled
21-vertex C4-free graph with 50 edges; the independent finite replay below
reads that exact sparse6 data and verifies k=0. At q=2 exhaustive labelled
enumeration with the degree-two class fixed as vertices 0, 1, 2 gives 72 C4-free graphs with k=2 and 24 with k=0.
    https://users.cecs.anu.edu.au/~bdm/data/extremal.html
    https://users.cecs.anu.edu.au/~bdm/data/extremal/c4_n21e50.s6
Clapham, Flockhart and Sheehan, Graphs without four-cycles (1989),
    https://doi.org/10.1002/jgt.3190130107 .
"""
from collections import Counter
from itertools import combinations
import json


def degree_graphs(degrees):
    rows = [0] * len(degrees)
    def extend(i):
        if i == len(degrees):
            yield tuple(rows)
            return
        need = degrees[i] - rows[i].bit_count()
        available = [j for j in range(i+1,len(rows)) if rows[j].bit_count() < degrees[j]]
        if not 0 <= need <= len(available):
            return
        for chosen in combinations(available,need):
            for j in chosen:
                rows[i] ^= 1<<j
                rows[j] ^= 1<<i
            yield from extend(i+1)
            for j in chosen:
                rows[i] ^= 1<<j
                rows[j] ^= 1<<i
    yield from extend(0)


def check_graph(rows,q,t):
    n = len(rows)
    assert n == q*q+q+1-t
    degrees = [r.bit_count() for r in rows]
    full = (1<<n)-1
    low = sum(1<<i for i,d in enumerate(degrees) if d==q)
    ordinary = full^low
    c = low.bit_count()
    assert all(d in (q,q+1) for d in degrees)
    leave = [0]*n
    for i,j in combinations(range(n),2):
        codeg = (rows[i]&rows[j]).bit_count()
        if codeg > 1:
            return None
        if codeg == 0:
            leave[i] |= 1<<j
            leave[j] |= 1<<i
    z = [(r&low).bit_count()-(t+1)*(ordinary>>i&1) for i,r in enumerate(rows)]
    mismatch = sum(1<<i for i in range(n) if (leave[i].bit_count()-degrees[i])%2)
    k = mismatch.bit_count()
    assert k%2 == 0 and all((mismatch>>i&1)==z[i]%2 for i in range(n))
    assert all(((rows[i]&mismatch).bit_count()-(leave[i]&ordinary).bit_count())%2==0 for i in range(n))
    total = sum(z)
    negatives = sum(v<0 for v in z)
    positives = sum(v>0 for v in z)
    total_low = sum(z[i] for i in range(n) if low>>i&1)
    twice_e_ordinary = sum((r&ordinary).bit_count() for i,r in enumerate(leave) if ordinary>>i&1)
    constant = c*(c-1)-(2*t+1)*total-t*(t+1)*(n-c)-t*(n-2*c)
    assert total == (q+t+1)*c-(t+1)*n
    assert constant+2*t*total_low-sum(v*v for v in z) == twice_e_ordinary
    assert twice_e_ordinary <= total+negatives+positives+(q+1)*k
    assert 2*positives <= total+k
    if t==0 and c==q+1:
        assert q-max(z)<=2*k+1
    return k


def mckay_example():
    # At order 21 each sparse6 (b,x) pair uses precisely one six-bit unit.
    data = ':T__@_bbC`CaD`EdFG_BgHIcEaFKiJKLeFIaCJ_HKbGLnOPQ`DMR'
    n=ord(data[1])-63
    assert n==21
    rows=[0]*n
    v=0
    for char in data[2:]:
        code=ord(char)-63
        v += code>>5
        x=code&31
        if max(x,v)>=n:
            break
        if x>v:
            v=x
        else:
            assert x<v and not(rows[x]>>v&1)
            rows[x]|=1<<v
            rows[v]|=1<<x
    assert sum(r.bit_count() for r in rows)==100
    return rows


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without Python optimization')
    census=Counter(check_graph(rows,2,0) for rows in degree_graphs([2]*3+[3]*4))
    assert census=={None:457,0:24,2:72}
    assert check_graph(mckay_example(),4,0)==0
    count=0
    for t in range(2,22,2):
        for j in range(1,41):
            q=t*t*(t+1)+2*j
            n=q*q+q+1-t
            c=(t+1)*(q-t)+1
            s=(q+t+1)*c-(t+1)*n
            f=c*(c-1)-(2*t+1)*s-t*(t+1)*(n-c)-t*(n-2*c)
            assert s==q-t*t*(t+1)>0
            assert f-s*s==t*(t-1)*(t+2)*s
            assert (2*t*(t-1)*(t+2)-3)*s>0
            count+=1
    print(json.dumps({'q2_cyclic':census[None],'q2_k0':census[0],'q2_k2':census[2],
                      'q4_catalogued_extremal_k':0,'shifted_formula_replays':count}))
