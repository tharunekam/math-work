"""Replay rational physical half mixtures on each closed parameter prism of cone 301."""
from fractions import Fraction as Q
from itertools import permutations,combinations_with_replacement
from pathlib import Path
import json,sys
ORDERINGS=set(permutations(range(3)))
ROOT=((Q(0),)*3,(Q(0),Q(0),Q(1)),(Q(0),Q(1,2),Q(1,2)),(Q(1,3),)*3)
def mid(a,b):return tuple((x+y)/2 for x,y in zip(a,b))
def polar(x,y,z):return 2*z-(x+y)/2
def price_shapes(r,ordered):
    m=Q(2,5)-2*r;a=Q(1,2)-r
    if ordered:
        return [(0,0,0),(m,0,0),(m,m,0),(a/3,)*3,(m,(a-m)/2,(a-m)/2),(m,m,a-2*m)]
    return [(0,0,0)]+[tuple(m*(i==j)for i in range(3))for j in range(3)]+[tuple(m*(i!=j)for i in range(3))for j in range(3)]+[tuple(a-2*m if i==j else m for i in range(3))for j in range(3)]
def run(path):
    packet=json.loads(Path(path).read_bytes());bound=Q(packet['target']);views=[]
    if 'tree'in packet:views=[(None,None,packet['tree'])]
    else:
        seen=set()
        for key,tr in packet['trees'].items():
            code,*low=key.split(':');order=tuple(map(int,code));assert order in ORDERINGS
            pair=tuple(map(int,low[0]))if low else None;assert pair in (None,(0,1),(0,2),(1,2))
            views.append((order,pair,tr));seen.add((order,pair))
        expected={(o,l)for o in ORDERINGS for l in ([(0,1),(0,2),(1,2)]if views[0][1] is not None else [None])}
        assert seen==expected
    stats=[];cl=0
    for order,low,tree in views:
        def leaf(lo,hi,B,w):
            nonlocal cl
            assert len(w)==13 and all(type(i)is int and i>=0 for i in w)and sum(w)>0
            D=sum(w);terminal=[]
            def eval_at(r,b):
                t=[r*(1-v)for v in b];rp=sum(t)-r
                result=[]
                for raw in price_shapes(r,order is not None):
                    p=raw if order is None else tuple(raw[order.index(i)]for i in range(3))
                    q=tuple(Q(2,5)-max(t[j]for j in range(3)if j!=i)-p[i]for i in range(3))
                    policies=[]
                    for mass,ps in [(r,p),(rp,q)]:
                        for i,j in permutations(range(3),2):
                            l=mass-t[i];assert 0<=l<=t[j]
                            density=Q(2,3)if low==tuple(sorted((i,j)))else 1
                            policies.append(t[i]*ps[i]+l*ps[j]+t[i]*l*density)
                    peak=Q(2,5)-2*r if order is None else p[order[0]]
                    policies.append(r*peak+Q(2,25)*r*r)
                    result.append(sum(m*v for m,v in zip(w,policies))/D)
                return result
            caps=[]
            for r in [lo,(lo+hi)/2,hi]:
                tip=[eval_at(r,b)for b in B];terms=[]
                for i,j in combinations_with_replacement(range(4),2):
                    if i==j:terms.extend(tip[i])
                    else:terms.extend(polar(x,y,z)for x,y,z in zip(tip[i],tip[j],eval_at(r,mid(B[i],B[j]))))
                caps.append(terms)
            for a,c,b in zip(*caps):terminal.extend((a,polar(a,b,c),b))
            assert max(terminal)<=bound
            cl+=len(terminal);stats.append(max(terminal))
        def trace(lo,hi,B,tree):
            if isinstance(tree,list):leaf(lo,hi,B,tree);return
            assert set(tree)=={'cut','children'}and len(tree['children'])==2
            c=tree['cut'];l,r=tree['children']
            if c=='r':
                a=(lo+hi)/2;trace(lo,a,B,l);trace(a,hi,B,r)
            else:
                i,j=c;assert 0<=i<4 and 0<=j<4 and i!=j
                a=mid(B[i],B[j])
                trace(lo,hi,[a if v==i else x for v,x in enumerate(B)],l)
                trace(lo,hi,[a if v==j else x for v,x in enumerate(B)],r)
        trace(Q(1,10),Q(7,50),ROOT,tree)
    r=Q(7,50);outer=Q(1,50)-(12*r-1)*(8*r-1)/50
    assert outer<=bound and 192*r-20>0
    return dict(target=str(bound),parameter_prisms=len(stats),price_and_bernstein_controls=cl,
        largest_inner_control=str(max(stats)),outer_wagner_bound=str(outer),
        uniform_energy_upper=str(max(outer,max(stats))))
if __name__=='__main__':
    for s in sys.argv[1:]:print(json.dumps(run(s),indent=2))
