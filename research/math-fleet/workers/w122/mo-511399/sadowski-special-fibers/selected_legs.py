"""Certify both square-norm equations on selected rank-jumping specializations."""
import json,sys
from math import prod,isqrt
from short_units import short_unit
from paired_pell import *
from w10_follow import factors
def run(t,index,period):
    S,abc,all_ds=data(t)
    r=json.loads((root/f'short-units-{t}-{period}.json').read_text())[index];d=r['squarefree']
    assert d in all_ds and len(r['options'])>=2
    legs=[]
    for bits,D,i,j,n in r['options'][:2]:
        E,F,m=short_unit(D,period)
        assert E.bit_length()==bits and n==m
        legs.append(make_leg(abc[i],abc[j],D,E,F))
    name=f'{t}-class-{index}'
    (root/f'paired-legs-{name}.json').write_text(json.dumps([dict(squarefree=d,legs=legs)],separators=(',',':'))+'\n')
    # The cheaper norm leg can be used for the independent finite enumeration.
    g=legs[0];v=10**1000;hits={}
    for X,V in fast_records(g['D'],g['k'],factors(g['k']),g['h']*v+g['g']):
        x,m=divmod(X-g['g'],g['h'])
        if m or x<=0:continue
        w=[1+a*x for a in abc]
        if not all(k%c==0 and isqrt(k//c)**2==k//c for k,c in zip(w,d)):continue
        y=isqrt(prod(w));assert y*y==prod(w);hits[x]=y
    (root/f'pell-projection-{name}-1000.json').write_text(json.dumps(dict(abc=abc,squarefree_parts=d,bound=str(v),marks=sorted(hits.items())),indent=2)+'\n')
    print(name,[(l['D'],len(l['seeds'])) for l in legs],sorted(hits),flush=True)
    from paired_reduction import main
    main(name,'')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
