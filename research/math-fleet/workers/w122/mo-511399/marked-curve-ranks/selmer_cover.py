"""Build the small set of everywhere locally soluble full-2-descent cosets."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod,isqrt
from pathlib import Path
import json,gzip
from rank_bounds import symbol,insert,vp

def qsym(z,p):return symbol(z.numerator,p)^symbol(z.denominator,p)

def bits_to_d(u,S):
    return prod(p for i,p in enumerate(S) if u>>i&1)

def run():
    olds={tuple(r['abc']):r for r in map(json.loads,gzip.open('two-orig-certificates.jsonl.gz','rt'))}
    certs={tuple(r['abc']):r for r in map(json.loads,open('independent-heights.jsonl'))}
    thirds={tuple(r['abc']):r for r in json.load(open('extension-witnesses.json'))}
    rows=list(map(json.loads,open('all-rank-full.jsonl')));cases=[];audit=[];gap=[]
    for record in rows:
        abc=tuple(record['abc']);a,b,c=abc;D=a*b*c;e=(-a*b,-a*c,-b*c);S=[-1]+record['primes'];n=len(S)
        # Construct allowed generators with one bit per supported coordinate at each prime.
        cols=[]
        for j,p in enumerate(S):
            if p==-1:cols.append((1<<j)|(1<<(j+n)));continue
            live=[any((v-w)%p==0 for w in e if w!=v) for v in e]
            if live[0] and live[1]:cols.append((1<<j)|(1<<(n+j)))
            if live[0] and live[2]:cols.append(1<<j)
            if live[1] and live[2] and not live[0]:cols.append(1<<(j+n))
        # Intersect the candidate span with each explicitly listed local subgroup, one place at a time.
        for p,I,_ in record['places']:
            k=3 if p==2 else 2;units=[symbol(z,p) for z in S];target=set(I);out=[]
            def loc(v):
                x=0
                for i,z in enumerate(units):
                    if v>>i&1:x^=z
                    if v>>(n+i)&1:x^=z<<k
                return x
            # Work modulo the local subspace by reducing to a fixed canonical representative.
            basis={}
            for w in cols:
                z=min(loc(w)^u for u in target)
                while z:
                    h=z.bit_length()-1
                    if h not in basis:basis[h]=(z,w);break
                    a0,b0=basis[h];z^=a0;w^=b0
                if not z:out.append(w)
            cols=out
        assert len(cols)-2==record['upper']
        values=[0]
        for u in cols:values.extend(v^u for v in values[:])
        allowed=set(values);assert len(values)==len(allowed)
        r=olds[abc];ps=[tuple(map(Q,P)) for P in r['initial']]
        for s in r['steps']:ps[s['replaced_index']]=tuple(map(Q,s['half']))
        if abc in thirds:ps.append(tuple(map(Q,thirds[abc]['third'])))
        ps.extend(tuple(map(Q,P)) for P in r['torsion'] if P)
        for u,v,y in certs[abc]['added']:ps.append((D*Q(u,v),D*Q(int(y),v*v)))
        got={0}
        for x,y in ps:
            cls=0
            for j,r0 in enumerate(e[:2]):
                z=x-r0 if x!=r0 else Q(prod(r0-r1 for r1 in e if r1!=r0))
                bits=int(z<0)
                for l,p in enumerate(S[1:],1):bits|=((vp(z.numerator,p)[0]+vp(z.denominator,p)[0])%2)<<l
                u=z/bits_to_d(bits,S);assert u>0 and isqrt(u.numerator)**2==u.numerator and isqrt(u.denominator)**2==u.denominator
                cls|=bits<<(j*n)
            assert cls in allowed;got|={v^cls for v in got}
        lower=len(got).bit_length()-3;assert lower>=record['lower'];audit.append([abc,lower,record['upper']])
        if got==allowed:continue
        cos=0
        while allowed-got:
            v=min(allowed-got);cl={v^w for w in got};allowed-=cl;cos+=1
            for u in sorted(cl):
                v0=u%(1<<n);v1=u>>n
                ds=[bits_to_d(s,S) for s in (v0,v1,v0^v1)]
                cases.append([abc,cos,ds])
        gap.append((abc,record['upper']-lower))
    Path('selmer-global-audit.json').write_text(json.dumps(audit,separators=(',',':'))+'\n')
    Path('selmer-cover-cases.json').write_text(json.dumps(cases,separators=(',',':'))+'\n')
    with open('selmer-cover-input.txt','w') as out:
        for abc,cos,ds in cases:print(*abc,cos,*ds,file=out)
    print(len(rows),'global quotient comparisons',len(gap),'unsettled',len(cases),'covering representatives',gap)
if __name__=='__main__':run()
