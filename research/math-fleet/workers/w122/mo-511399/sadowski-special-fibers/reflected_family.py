"""Determine all reflected roots on the first positive Pell parameter fibers."""
import json,sys
from itertools import combinations
from math import isqrt,prod
from pathlib import Path
from sympy import primerange
from integral_classes import mask,integer,necessary
from paired_pell import make_leg
from paired_reduction import main as close
from short_units import short_unit
from fast_project import fast_records
from w10_follow import factors,squarefree_choices
root=Path(__file__).resolve().parent
def run(t):
    row=next(v for v in map(json.loads,(root/'seed-ranks.jsonl').read_text().splitlines()) if v['t']==t)
    S=[-1]+row['primes'];b=12*t+7;c=12*t*t+19*t+8;abc=[c-b,c-1,c]
    pairs=[(u*v,u,v) for u in squarefree_choices(factors(b-1)) for v in squarefree_choices(factors(b))]
    initial=len(pairs);stages=[]
    for p in sorted(set(S[1:])|set(primerange(2,100))):
        pairs=[d for d in pairs if necessary(p,abc,d)]
        stages.append([p,len(pairs)])
    proved=[];allhits=set();skip=[]
    for idx,ds in enumerate(pairs):
        legs=[]
        if ds==(1,1,1):
            units=[(0,2,96*t**3+176*t*t+102*t+17,8*t+6),(1,2,2*c-1,2)]
            for i,j,E,F in units:
                D=abc[i]*abc[j];D0=integer(mask(D,S),S)
                F*=isqrt(D//D0)
                assert E*E-D0*F*F==1
                legs.append(make_leg(abc[i],abc[j],D0,E,F))
        else:
            options=[]
            for i,j in combinations(range(3),2):
                D=integer(mask(abc[i]*abc[j]*ds[3-i-j],S),S)
                if D<=1:continue
                z=short_unit(D,15000)
                if z:
                    E,F,n=z;options.append((E.bit_length(),D,i,j,E,F))
            if len(options)<2:skip.append(ds);continue
            for _,D,i,j,E,F in sorted(options)[:2]:legs.append(make_leg(abc[i],abc[j],D,E,F))
        if legs[0]['D']==legs[1]['D'] or legs[0]['h']*legs[1]['k']==legs[1]['h']*legs[0]['k']:raise ValueError('dependent forms')
        name=f'reflected-{t}-class-{idx}'
        (root/f'paired-legs-{name}.json').write_text(json.dumps([dict(squarefree=ds,legs=legs)],separators=(',',':'))+'\n')
        B=10**1000;hits={}
        g=min(legs,key=lambda l:l['k'])
        for U,V in fast_records(g['D'],g['k'],factors(g['k']),g['h']*B+g['g']):
            x,mod=divmod(U-g['g'],g['h'])
            if mod or x<=0:continue
            w=[1+a*x for a in abc]
            if not all(v%d==0 and isqrt(v//d)**2==v//d for v,d in zip(w,ds)):continue
            y=isqrt(prod(w));assert y*y==prod(w);hits[x]=y
        if ds==(1,1,1):assert 16*c-8 in hits
        (root/f'pell-projection-{name}-1000.json').write_text(json.dumps(dict(abc=abc,squarefree_parts=ds,bound=str(B),marks=sorted(hits.items())),indent=2)+'\n')
        close(name,'');allhits.update(hits);proved.append(ds)
    out=dict(t=t,coefficients=abc,initial_classes=initial,sieve=stages,surviving=pairs,completed=proved,unresolved=skip,confirmed=sorted(allhits))
    (root/f'reflected-family-{t}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(t,len(pairs),len(proved),sorted(allhits),flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
