"""Extend a paired-Pell certificate to long periods selected by regulator estimates."""
from itertools import combinations
from math import prod
from pathlib import Path
import json,sys
from sympy import factorint
from flint import fmpz
from long_pell import large_unit,long_records
from wide_gap import paircheck
from prescribed_rank import root
from hashlib import sha256

def do(i,j):
    f=root/f'wide-paired-{i}.json';rec=json.loads(f.read_bytes());z=rec['classes'][j];abc=rec['abc']
    hintfile=root/f'wide-estimate-{i}.json'
    if not hintfile.exists():hintfile=root/'wide-missing-regulators.json'
    hints=next(v for ix,jx,v in json.loads(hintfile.read_bytes()) if (ix,jx)==(i,j))
    Ds={prod(p for p,e in factorint(abc[l]*abc[m]*z['squarefree'][3-l-m]).items() if e%2):(l,m) for l,m in combinations(range(3),2)}
    ops=[];legs=[];limit=rec['limit']
    for estimate,D in hints[:2]:
        l,m=Ds[D];lim=4*estimate+100;unit=large_unit(D,lim);assert unit is not None;E,F,period=unit
        a,b=abc[l],abc[m];k=b-a;h=2*a*b;g=a+b
        maxU=int(((fmpz(k)**2*(fmpz(E)+1))//2).isqrt());seed={(k,0)}
        for u,v in long_records(D,k,factorint(k),maxU):seed.update(((u,v),(u,-v)))
        op=[E.bit_length(),D,l,m,period];ops.append(op)
        legs.append(dict(h=h,g=g,k=k,D=D,E=E,F=F,seeds=sorted(seed)));limit=max(limit,period)
        print('LEG',i,j,D,period,E.bit_length(),len(seed),flush=True)
    z['legs']=ops;proof=paircheck(*legs);assert 8000*int(proof['max_q'])<10**285
    cert=dict(index=i,abc=abc,squarefree=z['squarefree'],curve_rank_upper=rec['rank'],legs=[dict(D=l['D'],seed_count=len(l['seeds']),unit_bits=l['E'].bit_length(),unit_sha256=sha256(fmpz(l['E']).str().encode()).hexdigest()) for l in legs],**proof)
    # Independent class metadata prevents concurrent updates to a shared curve record.
    out=dict(index=i,class_id=j,limit=limit,options=ops,bound=cert)
    (root/f'wide-long-class-{i}-{j}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('GAP',i,j,proof['pairs'],flush=True)

if __name__=='__main__':do(*map(int,sys.argv[1:]))
