"""Independent monic addition, polynomial normalization, and exact Pell checks for the cyclic multiples."""
from collections import Counter
from math import gcd
from itertools import product
import json,sys
from check_conic import hom
from conic_sections import P,Rat,root
from conic_divisors import g0
from pell_group_sections import A,B,equal
from verify_group_sections import coordinate,bounds,points

t=Rat(P([13,-4,-1]),g0)
s=2+Rat(P([0,1]))*(t+1)
def poly(values):
    v=Rat(0)
    for c in reversed(values):v=v*t+c
    return v
def regular(q):
    d=q.d
    while d%g0==0:d//=g0
    return d.degree()==0 and q.n.degree()<=q.d.degree()
def read(name):return json.loads((root/name).read_text())
def classifications():
    table={tuple(z['word']):z for z in read('regular-short-sections.json')}
    checked=set()
    for i,j,k in product(range(-3,4),range(-2,3),range(-2,3)):
        if next((v for v in (i,j,k) if v),1)<0:continue
        for l in range(4):
            w=i,j,k,l;x=coordinate(w)
            if x is None:continue
            X=9*A*x+3*B
            if not regular(X):assert w not in table;continue
            checked.add(w);row=table[w];d=row['denominator']
            assert equal(d*X,poly(row['t_polynomial'])+s*poly(row['s_coefficient']))
            assert 8%d==0
    assert checked==set(table) and len(checked)==26
    return table
def run(R,first):
    regular_table=classifications()
    cues={tuple(r['word']):r for r in map(json.loads,(root/'pell-multiple-rays.jsonl').read_text().splitlines())}
    stats=Counter();checked=0;finite=0;exall=Counter()
    for j,k in product(range(-R,R+1),repeat=2):
        i=first
        if sum(map(abs,(i,j,k)))>R or gcd(i,j,k)!=1 or next(v for v in (i,j,k) if v)<0:continue
        for e in range(4):
            w=i,j,k,e;row=cues[w];checked+=1;x=coordinate(w);assert x is not None
            X=9*A*x+3*B
            if regular(X):
                assert w in regular_table and row['method']=='regular short coordinate'
                stats['regular_infinite' if regular_table[w]['integral_orbits'] else 'regular_never_integral']+=1
                continue
            assert row['method']=='finite integral short coordinates'
            cutoff,h=bounds(X);d=max(X.n.degree(),X.d.degree());exceptions=[]
            for u,v,delta,t0,s0 in points(cutoff.bit_length()):
                if v>cutoff:continue
                finite+=1;a,b=hom(X.n,u,v,d),hom(X.d,u,v,d)
                if b and a%b==0:exceptions.append(t0)
            assert set(exceptions)==set(row['exceptional'])
            stats['finite_with_exception' if exceptions else 'finite_no_exception']+=1;exall.update(exceptions)
    res=dict(radius=R,first=first,checked=checked,finite=finite,counts=dict(stats),exceptional=sorted(exall.items()))
    (root/f'ray-independent-{R}-{first}.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
    print(res,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
