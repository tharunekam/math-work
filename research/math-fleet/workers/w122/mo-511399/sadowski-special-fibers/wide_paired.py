"""Select two independent Pell equations for every admissible class on incomplete-rank models."""
from itertools import combinations
from math import isqrt
import json,sys
from integral_classes import kernel,mask,integer,necessary
from recover_cover import classes,rank_record
from short_units import short_unit
from long_pell import large_unit
from stream_wide import data_index
from prescribed_rank import root
from segments import rows

def profile(idx,limit):
    abc=data_index()[idx]['abc'];a,b,c=abc
    r=rank_record(idx,abc)
    sel,S,_,_=classes(abc,r['reduced']);_,words=kernel(sel);n=len(S)
    candidates=[];units={}
    for v in words:
        u,w=v&((1<<n)-1),v>>n
        ds=[integer(k^mask(z,S),S) for k,z in ((u^w,b*c),(w,a*c),(u,a*b))]
        if min(ds)<0 or not all(necessary(p,abc,ds) for p in set(S[1:])|{2}):continue
        legs=[]
        for i,j in combinations(range(3),2):
            D=integer(mask(abc[i]*abc[j]*ds[3-i-j],S),S)
            if D not in units:units[D]=(large_unit if limit>25000 else short_unit)(D,limit) if D!=1 else None
            if D==1:legs.append([0,D,i,j,0])
            elif units[D]:
                E,F,k=units[D];legs.append([E.bit_length(),D,i,j,k])
        legs.sort();candidates.append(dict(squarefree=ds,legs=legs))
    rec=dict(index=idx,abc=abc,rank=sel['upper'],admissible=len(candidates),limit=limit,classes=candidates)
    print(idx,abc,len(words),len(candidates),[(z['legs'][0][0] if z['legs'] else None,z['legs'][1][0] if len(z['legs'])>=2 else None) for z in candidates],flush=True)
    (root/f'wide-paired-{idx}.json').write_text(json.dumps(rec,separators=(',',':'))+'\n')

if __name__=='__main__':profile(*map(int,sys.argv[1:]))
