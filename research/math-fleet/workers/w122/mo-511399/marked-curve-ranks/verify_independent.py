"""Replay independent-height witnesses using complete finite elliptic-curve quotient tables."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path
import gzip,json,sys
from verify_external_sat import char_map,qmod,rank

def verify(oldfile,heightfile,certfile,checksmall=True):
    old={tuple(r['abc']):r for r in map(json.loads,gzip.open(oldfile,'rt'))}
    thirds={tuple(r['abc']):r for r in json.load(open('extension-witnesses.json'))}
    heights={tuple(r[0]):r[1] for r in map(json.loads,open(heightfile))}
    cert={tuple(r['abc']):r for r in map(json.loads,open(certfile))}
    assert heights.keys()==cert.keys()
    hist=Counter();finite=0;exact=0;small=0
    for abc,xs in heights.items():
        a,b,c=abc;e=(-a*b,-a*c,-b*c);d=a*b*c;r=old[abc]
        checked=set()
        for u,v,z in xs:
            assert gcd(u,v)==1 and v>0 and u!=0 and int(z)>0 and int(z)**2==v*prod(v+k*u for k in abc)
            checked.add((u,v,int(z)));exact+=1
        assert len(checked)==len(xs)
        if checksmall:
            expected=set()
            for v in range(1,17):
                for u in range(-(v//a),129):
                    if not u or (v==1 and u>0) or gcd(u,v)>1:continue
                    n=v*prod(v+k*u for k in abc)
                    if n>0 and isqrt(n)**2==n:expected.add((u,v,isqrt(n)))
            assert {p for p in checked if abs(p[0])<=128 and p[1]<=16}==expected
            small+=len(expected)
        z=cert[abc];bas=[tuple(map(Q,p)) for p in r['initial']]
        for s in r['steps']:bas[s['replaced_index']]=tuple(map(Q,s['half']))
        if abc in thirds:bas.append(tuple(map(Q,thirds[abc]['third'])))
        bas.extend(tuple(map(Q,T)) for T in r['torsion'] if T)
        extra=[]
        for u,v,zz in z['added']:
            assert (u,v,int(zz)) in checked
            extra.append((d*Q(u,v),d*Q(int(zz),v*v)))
        ps=bas+extra;assert all(y*y==prod(x-r for r in e) for x,y in ps)
        cols=[0]*len(ps);tables={}
        for i,(p,j) in enumerate(z['rows']):
            if p not in tables:tables[p]=char_map(p,tuple(v%p for v in e))
            for h,(x,y) in enumerate(ps):
                P=None if x.denominator%p==0 else (qmod(x,p),qmod(y,p))
                cols[h]|=(tables[p][P]>>j&1)<<i
        assert rank(cols[:len(bas)])==z['rank_before'] and rank(cols)==z['rank_before']+len(extra)
        finite+=len(z['rows']);hist[len(extra)]+=1
    print(len(heights),'sources',exact,'exact finite points',small,'direct small-box hits',finite,'independent finite-field rows',dict(sorted(hist.items())))
if __name__=='__main__':
    verify('two-orig-certificates.jsonl.gz',*sys.argv[1:])
