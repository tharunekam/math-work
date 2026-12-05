"""Search quotient generators of unbounded order outside the previously 2-saturated group."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
from sympy import primerange
import gzip,json
from highrank_saturate import column

def insert(piv,x):
    while x:
        k=x.bit_length()-1
        if k not in piv:piv[k]=x;return True
        x^=piv[k]
    return False

def qmod(x,p):return x.numerator*pow(x.denominator,-1,p)%p

def run():
    inputs={tuple(r['abc']):r for r in map(json.loads,gzip.open('two-orig-certificates.jsonl.gz','rt'))}
    thirds={tuple(r['abc']):r for r in json.load(open('extension-witnesses.json'))}
    total=0;out=open('independent-heights.jsonl','w',buffering=1);raw=open('independent-words-input.txt','w',buffering=1)
    for (abc,found,qs,checks) in map(json.loads,open('height131k-by256.jsonl')):
        a,b,c=abc;d=a*b*c;e=(-a*b,-a*c,-b*c);r=inputs[tuple(abc)]
        points=[tuple(map(Q,p)) for p in r['initial']]
        for s in r['steps']:points[s['replaced_index']]=tuple(map(Q,s['half']))
        tor=[tuple(map(Q,p)) for p in r['torsion'] if p]
        if tuple(abc) in thirds:points.append(tuple(map(Q,thirds[tuple(abc)]['third'])))
        rows=[];coord=[]
        for l in primerange(3,401):
            rr=[z%l for z in e]
            if len(set(rr))<3:continue
            rows.extend([[int(l),0],[int(l),1]]);coord.append((int(l),rr))
        def col(P):
            v=0
            for i,(l,rr) in enumerate(coord):
                k,j,_=column(P,rr,l);v|=k<<(2*i);v|=j<<(2*i+1)
            return v
        old=points+tor;piv={};cols=[]
        for P in old:
            w=col(P);cols.append(w);insert(piv,w)
        init=len(piv);new=[];tags=[]
        for u,v,k in sorted(found,key=lambda h:(max(abs(h[0]),h[1]),abs(h[0]),h[1])):
            assert int(k)**2==v*(v+a*u)*(v+b*u)*(v+c*u)
            P=(d*Q(u,v),d*Q(int(k),v*v));w=col(P)
            if insert(piv,w):new.append(P);tags.append([u,v,str(k)]);cols.append(w)
        # Restrict to independent row characters, giving compact certificates even in high rank.
        rp={};wits=[]
        for j,row in enumerate(rows):
            u=sum(((w>>j)&1)<<i for i,w in enumerate(cols))
            if insert(rp,u):wits.append(row)
        assert len(rp)==len(piv)
        print(json.dumps(dict(abc=abc,points=len(found),rank_before=init,added=tags,rows=wits),separators=(',',':')),file=out)
        if new:
            # T4 is present in tor, comparison against the fully saturated starting group.
            print(*e,len(points),len(new),0,len(tor),*(v for P in points+new for v in P),
                  *(v for T in tor for v in (*T,0)),file=raw)
        total+=len(new)
    print('independent points',total)
if __name__=='__main__':run()
