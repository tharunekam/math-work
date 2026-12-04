"""Reconstruct each signature collision and test its additive roots."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd,lcm
from itertools import combinations
import json,sys
from data import *
sys.path.insert(0,str(here.parent))
from weighted_completion_verify import add,mul,rc,verify
sys.set_int_max_str_digits(0)
@lru_cache(None)
def pt(c):
    z=None
    for i,P in zip(c,[*G,T],strict=True):z=add(z,mul(P,i))
    assert z and z[1]**2==z[0]**3+16*d*d
    return (z[1]+4*d)/(8*d)
def run(file):
    cnt={}
    for line in (here/file).read_text().splitlines():
        kind,cls,*nums=line.split();cs=list(map(int,nums));vs=[pt(tuple(cs[i:i+12])) for i in range(0,len(cs),12)]
        a,*b=vs;qs=[rc((b[0]-a)/(u-a)) for u in b]
        assert all(rc(u/a) and rc((1-u)/(1-a)) for u in b)
        if None in qs:continue
        roots=[[z*rc(k) for z,k in zip(qs,k0)] for k0 in ([F(1)]*len(b),[u/a for u in b],[(1-u)/(1-a) for u in b])]
        assert all(row[i]**3+roots[0][0]**3==row[0]**3+roots[0][i]**3 for row in roots for i in range(len(row)))
        distinct=len(set(sum(roots,[])))==len(b)*3;positive=min(sum(roots,[]))>0
        cnt[kind,distinct,positive]=cnt.get((kind,distinct,positive),0)+1
        print('exact',kind,'classification',distinct,positive,'coset',cls,'coefficients',cs,flush=True)
        if distinct and positive:
            den=lcm(*(u.denominator for u in sum(roots,[])));out=[int(u*den) for u in sum(roots,[])];g=gcd(*out)
            if max(out).bit_length()<1000:print('primitive positive roots',*[a//g for a in out])
            if kind=='triple':
                raw={'kind':'additive_roots','roots':[[str(q) for q in row] for row in roots]}
                print('FULL VERIFIED WITNESS',verify(raw),flush=True);(here/'verified_witness.json').write_text(json.dumps(raw)+'\n')
    print('exact counts',cnt,flush=True)
if __name__=='__main__':run(sys.argv[1])
