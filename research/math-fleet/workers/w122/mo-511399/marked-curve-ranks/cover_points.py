"""Verify new rank witnesses on 2-covers and build fresh-coset search inputs."""
from collections import defaultdict,Counter
from fractions import Fraction as Q
from math import isqrt,prod
from pathlib import Path
import gzip,json
from highrank_saturate import pivots
from verify_external_sat import char_map,qmod,rank

def square(z):return z>=0 and isqrt(z.numerator)**2==z.numerator and isqrt(z.denominator)**2==z.denominator
def main():
    sources={tuple(r['abc']):r for r in map(json.loads,gzip.open('two-orig-certificates.jsonl.gz','rt'))}
    orig={tuple(r['abc']):r for r in map(json.loads,open('independent-heights.jsonl'))}
    third={tuple(r['abc']):r for r in json.load(open('extension-witnesses.json'))}
    bounds={tuple(r['abc']):r for r in map(json.loads,open('all-rank-full.jsonl'))}
    cand=defaultdict(set)
    for name in ['covering-first.jsonl','covering-deep.jsonl','covering-quartic-points.jsonl','last-pari-point.jsonl']:
        if not Path(name).exists():continue
        for abc,cos,d,i,s,q,N,Y in map(json.loads,open(name)):
            a,b,c=abc;e=(-a*b,-a*c,-b*c)
            x=Q(int(N),q*q);y=Q(int(Y),q**3);assert y*y==prod(x-ei for ei in e)
            assert all(square((x-ei)/di) for ei,di in zip(e,d))
            cand[tuple(abc)].add((x,y))
    stats=Counter()
    with open('coverage-rank-certs.jsonl','w') as f,open('cover-new-input.txt','w') as g:
        for abc,r in bounds.items():
            a,b,c=abc;e=(-a*b,-a*c,-b*c);s=sources[abc];ps=[tuple(map(Q,P)) for P in s['initial']]
            for v in s['steps']:ps[v['replaced_index']]=tuple(map(Q,v['half']))
            if abc in third:ps.append(tuple(map(Q,third[abc]['third'])))
            for u,v,y in orig[abc]['added']:ps.append((a*b*c*Q(u,v),a*b*c*Q(int(y),v*v)))
            tor=[tuple(map(Q,t)) for t in s['torsion'] if t];points=ps+tor
            before=r['lower'];high=r['upper'];picked=[];rows=[]
            for P in sorted(cand[abc],key=lambda P:(max(abs(P[0].numerator),P[0].denominator),P)):
                piv,w=pivots(points+picked+[P],tuple(map(Q,e)),601)
                if len(piv)>before+len(picked)+2:picked.append(P);rows=w
                if before+len(picked)==high:break
            if picked:
                cols=[0]*(len(points)+len(picked));tables={}
                for j,(p,i) in enumerate(rows):
                    if p not in tables:tables[p]=char_map(p,tuple(v%p for v in e))
                    for v,(x,y) in enumerate(points+picked):
                        T=None if x.denominator%p==0 else (qmod(x,p),qmod(y,p))
                        cols[v]|=(tables[p][T]>>i&1)<<j
                assert rank(cols[:len(points)])==before+2 and rank(cols)==before+2+len(picked)
                print(*e,len(ps),len(picked),0,len(tor),*(z for P in ps+picked for z in P),*(z for T in tor for z in (*T,0)),file=g)
            if abc in [(1,571,27409),(1,1824,269953)]:high-=2
            low=before+len(picked);assert low<=high
            stats[(low,high)]+=1
            print(json.dumps(dict(abc=abc,added=[list(map(str,P)) for P in picked],rows=rows,lower=low,upper=high),separators=(',',':')),file=f)
    print('rank histogram',dict(sorted(stats.items())),'exact',sum(v for (a,b),v in stats.items() if a==b))
if __name__=='__main__':main()
