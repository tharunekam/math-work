"""Exhibit actual four-cycles below the previous 3q/4 sufficient threshold."""
import hashlib
import json
from collections import defaultdict
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path

def check(q, t, k, a, multiplier, shift, full_half=False):
    assert q < 2*t and 4*k <= 3*q
    if full_half:
        assert t==q and 18<=q and q+2<2*k<=q+isqrt(q)
    else:
        assert t+isqrt(q)<2*k
    assert 1 < gcd(a,q) < q and gcd(multiplier,q)==1 and k%2==0 and k<t<=q
    labels = [(multiplier*i+shift)%q for i in range(t)]
    def adjacent(i,j):
        return 0 < min((i-j)%t,(j-i)%t) <= k//2
    neighbors = [{j for j in range(t) if adjacent(i,j)} for i in range(t)]
    assert all(len(ns)==k for ns in neighbors)
    row = lambda i: labels[i]%gcd(a,q)
    col = lambda i: (a*labels[i])%q
    r, s = gcd(a,q), q//gcd(a,q)
    forward = r >= s
    if not forward: row,col = col,row
    rows=defaultdict(list)
    for i in range(t):rows[row(i)].append(i)
    for same in rows.values():
        for i,j in combinations(same,2):
            colors={}
            for u in sorted(neighbors[i]&neighbors[j]):
                if col(u) in colors:
                    v=colors[col(u)]
                    delta=((labels[j]-labels[i])*labels[u])%q
                    assert delta==((labels[j]-labels[i])*labels[v])%q
                    x,y,z,w=(i,0),(j,delta),(u,labels[i]*labels[u]%q),(v,labels[i]*labels[v]%q)
                    edges=[(x,z),(z,y),(y,w),(w,x)]
                    assert len({x,y,z,w})==4
                    for (i0,u0),(i1,u1) in edges:
                        assert adjacent(i0,i1) and (u0+u1-labels[i0]*labels[i1])%q==0
                    return {'ring_order':q,'classes':t,'degree':k,'nonzero_nonunit':a,
                        'bound':'full half' if full_half else 'square root','factors':[r,s],'row_coloring':'quotient' if forward else 'principal ideal',
                        'label':{'multiplier':multiplier,'shift':shift},
                        'four_cycle':[x,z,y,w],'class_graph':'cyclic distance from 1 through degree/2'}
                colors[col(u)]=u
    raise AssertionError('no four-cycle')
cases=[(12,12,8,2,5,3),(12,12,8,6,7,1),(20,20,14,4,3,7),(30,30,18,2,7,4),
       (30,18,12,15,11,5),(49,49,30,7,11,2),(100,80,46,50,17,37),
       (126,78,46,2,5,29),(225,225,122,15,7,2),(255,255,136,3,2,0)]
strong=[(36,36,20,6,5,1),(49,49,26,7,2,13),(50,50,28,2,3,1),
        (81,81,42,9,7,3),(100,100,52,50,17,37),(225,225,114,15,7,2),(255,255,130,3,2,0)]
report={'cases':[check(*case) for case in cases]+[check(*case,full_half=True) for case in strong],
        'factorizations_tested':0,'orientations_tested':0,'half_cases':0}
for q in range(4,1201):
    for r in range(2,q//2+1):
        s,rem=divmod(q,r)
        if rem or s<2:continue
        report['factorizations_tested']+=1
        if q>=18:
            k=(q+2)//2+1
            big,small=max(r,s),min(r,s)
            assert (big<q and q+small<2*k) or (2*big<q and q+3*small<3*k)
            report['half_cases']+=1
        for t in {q//2+1,3*q//4,q}:
            k=(t+isqrt(q))//2+1
            assert ((r<t and t+s<2*k) or (s<t and t+r<2*k))
            report['orientations_tested']+=1
here=Path(__file__).resolve().parent
report['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
(here/'examples.json').write_text(json.dumps(report,indent=2)+'\n')
print(len(report['cases']),report['factorizations_tested'],report['orientations_tested'],report['half_cases'])
