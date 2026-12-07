#!/usr/bin/env python3
"""Zero-common-neighbor leave isolates in C4-free graphs.

Let G be a finite simple C4-free graph on N vertices with adjacency A and
degrees g. Its leave E joins distinct pairs having zero common neighbors.
Write l_v=deg_E(v), Z={v:l_v=0}, and D=max g. Each isolate z has even
original degree: G[N_G(z)] is a matching (two incident edges there give
a four-cycle), and every neighbor has a common neighbor with z, so none
is unmatched. Because A²=J+diag(g-1)-E, every w satisfies the exact rule
    |N_G(z) intersect N_E(w)|=(g_z-g_w)(1-A_zw).
The matrix identity and its general commutator were previously checked by
math-work worker W18, commit a0088ed29d4370d0b2885feef83fa4ae3257f398.

In particular every isolate is adjacent to every strictly higher-degree
vertex. If D is attained at least twice, at most one isolate has degree
below D (two would have two common neighbors). For a unique maximum, all
other isolates are its neighbors, hence at most D in number. If there
exists a second-highest degree, at most one isolate can have degree
strictly below it, by using a maximum and a second-highest vertex.

Let S denote the maximum-degree isolates, s=|S|>0, and let h_v count
original neighbors in S. Each pair in S has exactly one common neighbor,
so sum h=sD and sum h(h-1)=s(s-1). Hence the union W=N_G(S) has size
at least sD²/(D+s-1) whenever D+s-1>0. Summing the commutator over S gives
    (Eh)_v=(D-g_v)(s-h_v).
In particular a maximum-degree vertex has no leave neighbor in W. Thus
all leave neighbors of all maximum-degree vertices lie in the same set
of at most N-sD²/(D+s-1) vertices. At N=d²+(2c+1)d+O(1), fixed c>=0,
minimum degree >=d and d tending to infinity, D=d+O_c(1) by
D(d-1)<=N-1. If the density of zero rows is bounded below, then s is
also a positive fraction of N, and this common set has size O_c(d),
with the constant also depending on the density lower bound.

Low leave degrees. Let mu be the mean original degree, V=sum(g-mu)²,
and K=max_v(g_v-1+l_v). The centered row residual is
    R_v=N-1-g_v(mu-1)-l_v=(A(g-mu*1))_v.
W18's weighted estimate sum R²<=K V follows from the square identity:
for x of sum zero, ||Ax||²<=sum_v(g_v-1+l_v)x_v² by -2ab<=a²+b².
For any real 0<=L<mu-1 there is at most one original degree among vertices
with l_v<=L and |R_v|<(mu-1-L)/2. Indeed their degrees lie in one open
interval of length 1. Consequently, apart from at most
    4 K V / (mu-1-L)²
vertices, all leave degrees <=L occur in one original degree class. If the
strict interval contains no integer, every such vertex is exceptional.
At the fixed-c Ramsey orders above, V=O_c(d²), K=O_c(d), so this gives
O_{c,epsilon}(d) exceptions whenever L<=(1-epsilon)d, for fixed epsilon>0.
For example at most O_c(d) of the smaller of the two sets Z and odd-degree
vertices of leave degree one can occur, since their original parities differ.

Projective order. If D>=2 and N=D(D-1)+1, set f_v=D-g_v, and put
T={v:f_v>0}. The exact leave row formula is
    l_v=(D-1)f_v+(Af)_v.
Thus Z is precisely the complement of T union N_G(T). For q=D-1>13
Füredi's published edge bound implies sum f>=D, since 2|E(G)|<=q(q+1)².
If min g>=D-h with fixed integer h>=1, then b=|T|>=D/h. The incidence
sum I of degrees in T satisfies I>=b(D-h); two distinct members of T
have at most one common neighbor. Therefore
    |N_G(T)| >= I²/[I+b(b-1)] >= b(D-h)²/(D-h+b-1).
For fixed h this implies limsup |Z|/N <= h/(h+1) as D tends to infinity.
The finite denominators are used when positive, as is automatic for large D.
For h=1 this 1/2 limit is sharp in actual graphs. Over an odd prime power q,
use homogeneous triples and the symmetric bilinear form
B(v,w)=v_x w_z+v_z w_x-2v_y w_y. Remove the diagonal from orthogonality.
Distinct polar lines meet once. Absolute points form the conic consisting
of [1:s:s²] (s in the field) and [0:0:1]. No two of these points neighbor
one another. Each has original degree q. Every other point has degree q+1
and either zero or two absolute neighbors: orthogonality to [1:s:s²] is
x s²-2y s+z=0, counting a root at infinity when x=0, and a repeated root
can occur only on the conic. Counting the q(q+1) incidences out of the
absolute points shows that exactly q(q-1)/2 nonabsolute points have no
absolute neighbor. These are exactly Z by the preceding row formula.
The proportion tends to 1/2. No projective-plane existence assumption
is used in the upper bound.
Füredi (1996), https://doi.org/10.1006/jctb.1996.0052 ;
Füredi-Simonovits, Theorem 3.8, https://www.renyi.hu/~miki/FurediSimW.pdf .

One vertex below projective order. Suppose D>=4 even, N=D(D-1), and every
degree is D-1 or D, with actual maximum D. Write T for the low class, b=|T|,
k=b-D+1, r_i for internal original degrees on T, and y_j=l_j on the
high class. The local formula gives low leave degree D-2+r_i; every high
vertex has exactly 1+y_j original neighbors in T. Counting degrees in T
gives sum r+sum y=Dk.

Count pairs in T by their unique common neighbor, if present. Twice the
number of internal leave edges on T is b(b-1)-sum r_i(r_i-1)-sum y_j(y_j+1).
The same total is b(D-2)+sum r - (sum y-2e_H), where e_H counts leave
edges internal to the high class. Equating these expressions gives
    sum r² + sum y² + 2e_H = b k.
Hence k>=0 and k is odd by the handshake lemma, as D-1 is odd. If k=1
then b=D and the two moment equations imply r,y all lie in {0,1}, e_H=0.
For a high vertex, the number of its incident edges without a common
neighbor equals the number of unmatched neighbors in its induced original
neighborhood. This number is even, since its degree is even, and at most
y<=1; thus it is zero. Each odd-degree low vertex has at least one such
unmatched edge, necessarily to another low. Hence every r_i=1, and every
y_j=0. The lows induce an original matching, all leave edges lie on T,
and each low has leave degree D-1, so E[T] is complete. Adjoin a vertex
adjacent to all D lows. This repairs each old uncovered pair exactly once,
and the new vertex has exactly one common neighbor with every old vertex,
because each old vertex has one original neighbor in T. The enlarged graph
is D-regular. Its adjacency C satisfies C²=(D-1)I+J. On the constant
vector its eigenvalue is D and all others are +/-sqrt(D-1); its zero trace
would force D/sqrt(D-1) to be an integer. But D²/(D-1)=D+1+1/(D-1)
is not an integer. This excludes k=1.

It follows that b>=D+2 and |E(G)|<=(DN-D-2)/2. If a counts the high
vertices of nonzero leave degree, Cauchy gives (Dk)²<=(b+a)b k.
All lows are nonisolated in the leave; b+a=N-|Z|. Consequently
    |Z| <= N-ceil[D²(b-D+1)/b] <= N-ceil[3D²/(D+2)].
These last estimates use neither Füredi's theorem nor an assumption on
the set of maximum-degree isolates. They also apply when Z is empty.

Scope. At general fixed Ramsey offsets these constraints allow graphs
with sparse or empty Z. They do not exclude all C4-free graphs of the
minimum degree required by Erdős 552(ii). The exact shifted theorem is
about two consecutive degree classes and the stated order.

Finite checks below reproduce two shifted examples from Brendan McKay's
extremal C4-free catalogue and the elementary odd-prime polarity graphs.
https://users.cecs.anu.edu.au/~bdm/data/extremal.html
"""
from fractions import Fraction
from itertools import combinations
from math import ceil
import json


def decode(record):
    n=ord(record[1])-63
    width=(n-1).bit_length()
    bits=''.join(format(ord(c)-63,'06b') for c in record[2:])
    rows=[0]*n
    v=0
    for off in range(0,len(bits)-width,width+1):
        v+=int(bits[off])
        x=int(bits[off+1:off+width+1],2)
        if max(x,v)>=n:
            break
        if x>v:
            v=x
        else:
            assert x<v
            rows[x]|=1<<v
            rows[v]|=1<<x
    return rows


def projective(q):
    pts=[(1,x,y) for x in range(q) for y in range(q)]+[(0,1,x) for x in range(q)]+[(0,0,1)]
    rows=[0]*len(pts)
    for i,j in combinations(range(len(pts)),2):
        x,y=pts[i],pts[j]
        if (x[0]*y[2]+x[2]*y[0]-2*x[1]*y[1])%q==0:
            rows[i]|=1<<j
            rows[j]|=1<<i
    return rows


def check(rows):
    n=len(rows)
    e=[0]*n
    for i,j in combinations(range(n),2):
        cnt=(rows[i]&rows[j]).bit_count()
        assert cnt<=1
        if not cnt:
            e[i]|=1<<j
            e[j]|=1<<i
    g=[row.bit_count() for row in rows]
    d=max(g)
    zeros=[i for i,mask in enumerate(e) if not mask]
    maxzeros=sum(1<<i for i in zeros if g[i]==d)
    s=maxzeros.bit_count()
    for i in zeros:
        assert g[i]%2==0
        for j in range(n):
            assert (rows[i]&e[j]).bit_count()==(g[i]-g[j])*(1-(rows[i]>>j&1))
    if g.count(d)>=2:
        assert len(zeros)-s<=1
    else:
        assert len(zeros)-s<=d
    h=[(r&maxzeros).bit_count() for r in rows]
    assert sum(h)==s*d and sum(v*(v-1) for v in h)==s*(s-1)
    assert all(sum(h[j] for j in range(n) if e[i]>>j&1)==(d-g[i])*(s-h[i]) for i in range(n))
    mu=Fraction(sum(g),n)
    resid=[n-1-v*(mu-1)-r.bit_count() for v,r in zip(g,e)]
    bound=max(v-1+r.bit_count() for v,r in zip(g,e))*sum((v-mu)**2 for v in g)
    assert sum(v*v for v in resid)<=bound
    for limit in range(max(0,int(mu)-1)):
        delta=(mu-1-limit)/2
        good={g[i] for i in range(n) if e[i].bit_count()<=limit and abs(resid[i])<delta}
        assert len(good)<=1
    if n==d*(d-1)+1:
        lows={i for i in range(n) if g[i]<d}
        prescribed=[i for i in range(n) if i not in lows and all(not(rows[i]>>j&1) for j in lows)]
        assert zeros==prescribed
    if d>=4 and d%2==0 and n==d*(d-1) and min(g)>=d-1:
        ls=sum(1<<i for i in range(n) if g[i]<d)
        b=ls.bit_count()
        k=b-d+1
        rr=[(rows[i]&ls).bit_count() for i in range(n) if ls>>i&1]
        yy=[e[i].bit_count() for i in range(n) if not(ls>>i&1)]
        twice_h=sum((v&~ls).bit_count() for i,v in enumerate(e) if not(ls>>i&1))
        assert sum(rr)+sum(yy)==d*k
        assert sum(a*a for a in rr+yy)+twice_h==b*k
        assert b>=d+2 and len(zeros)<=n-ceil(Fraction(3*d*d,d+2))
    return n,d,len(zeros)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without Python optimization')
    small=check(decode(':K`?KGBbKlArLGyIFcXV'))
    larger=check(decode(':]__@_bbC`CaD`EdFG_BeFIiJaCKgHKLbGfJNaLN_MOcEQhIPR`DKdPQTkNRT`OSTeJPUaFRVbMWXYcLOW_HVX['))
    assert small==(12,4,3) and larger==(30,6,10)
    primes={}
    for q in (3,5,7,11,17):
        primes[q]=check(projective(q))
        assert primes[q]==(q*q+q+1,q+1,q*(q-1)//2)
    print(json.dumps({'shifted_n_D_isolates':[small,larger],'projective_n_D_isolates':primes}))
