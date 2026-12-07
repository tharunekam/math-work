"""Find a partition into blocks with surjective within-block control maps."""
import json
from pathlib import Path
import runpy

here=Path(__file__).resolve().parent
lib=runpy.run_path(str(here/"classify.py"))
T=lib["T"]
odd,rows,_=lib["parity_data"]()

def partition(free,maximum):
    predecessor=[None]*(T+1)
    predecessor[0]=0
    reached=0
    for start in range(T):
        if predecessor[start] is None:
            break
        pivots={}
        for n in range(start+1,min(start+maximum,T)+1):
            if not lib["free_at"](n,free):
                v=rows[n]>>(start+1)
                while v:
                    k=v.bit_length()-1
                    if k not in pivots:
                        pivots[k]=v
                        break
                    v^=pivots[k]
                if not v:
                    break
            if n>reached:
                predecessor[n]=start
                reached=n
        if reached==T:
            break
    assert predecessor[T] is not None
    cuts=[T]
    while cuts[-1]:
        cuts.append(predecessor[cuts[-1]])
    return cuts[::-1]

records={}
for w,m in zip(lib["POSITIVE"],(116,126,172)):
    cuts=partition(w,m)
    assert max(b-a for a,b in zip(cuts,cuts[1:]))==m
    records[str(w)]=cuts
print(json.dumps(records,sort_keys=True,separators=(",",":")))
