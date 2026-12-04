"""Recover cube roots and grids over the rationals for all local candidates."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from math import lcm,gcd
import sys,json
from weighted_completion_verify import add,mul,rc,verify
sys.set_int_max_str_digits(0)
here=Path(__file__).resolve().parent
lines=(here/'weighted_rank4_model.tsv').read_text().splitlines()
d=int(lines[0]);p0,p1,p2,*ks=[tuple(map(F,L.split())) for L in lines[1:]]
def run(which,rad,dep):
    pref=here/f'variable_{which}_{rad}_{dep}'
    ids=[tuple(map(int,l.split())) for l in pref.with_suffix('.indices').read_text().splitlines()]
    @lru_cache(None)
    def b(i):
        P=p0 if which else None
        for n,K in zip(ids[i],ks):P=add(P,mul(K,n))
        return (P[1]+4*d)/(8*d)
    for file in ['.pairs','.survivors']:
        counts=[0,0,0,0]
        for line in pref.with_suffix(file).read_text().splitlines():
            counts[0]+=1
            i,*js=map(int,line.split());v=b(i);vals=[b(j) for j in js]
            qs=[rc((vals[0]-v)/(a-v)) for a in vals]
            if None in qs:continue
            counts[1]+=1
            roots=[[q*r for q,a in zip(qs,vals) for r in [rc(z(a))]] for z in (lambda a:F(1),lambda a:a/v,lambda a:(1-a)/(1-v))]
            assert all(r[i]**3+r0[0]**3==r[0]**3+r0[i]**3 for r0 in [roots[0]] for r in roots[1:] for i in range(1,len(vals)))
            allv=sum(roots,[]);cs=[ids[j] for j in [i,*js]]
            if len(set(allv))!=len(allv):continue
            counts[2]+=1
            if min(allv)<=0:continue
            counts[3]+=1
            den=lcm(*(v.denominator for v in allv));nums=[int(n*den) for n in allv];gg=gcd(*nums)
            rr=[n//gg for n in nums]
            print('distinct positive',len(rr),'coefficients',cs,'primitive roots',rr if max(rr).bit_length()<500 else 'stored in coefficient reconstruction',flush=True)
            if len(rr)==9:
                data={'kind':'additive_roots','roots':[[str(n) for n in r] for r in roots]}
                vout=verify(data);print('FULL VERIFIED WITNESS',vout,flush=True)
                (here/'verified_witness.json').write_text(json.dumps(data)+'\n')
        print('coset',which,file,'residue/exact/distinct/positive',counts,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
