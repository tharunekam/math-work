"""Bound the 45-point suffix when the prefix contains a particular extremizer.
The resulting dual uses only actual four-term progressions. It needs no 45-bound.
"""
from pathlib import Path
import json, sys
import numpy as np
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from half_search import Halves,DENOMS

def find(mask,s):
    ids=s.right_state(mask); val,_,prices=s.right.solve()
    # Certify an upper bound on the suffix by conditioning every original row
    # on the selected prefix; choose the smallest integer bound with a witness.
    for cap in range(int(val+1.e-6),25):
        for den in DENOMS:
            ints=np.rint(den*prices).astype(np.int64)
            rows=[];cover=[0]*45;cost=0
            for j in np.flatnonzero(ints):
                M,w,q,a,d=s.rows[ids[j]]; c=int(ints[j])
                rows.append([a,d,w,w-q,c]);cost+=c*(w-q-(M&mask).bit_count())
                for i in range(45,90):
                    if M>>i&1:cover[i-45]+=c
            slack=sum(max(0,den-x) for x in cover)
            if cost+slack<(cap+1)*den:
                needed=set()
                for a,d,w,_,_ in rows:
                    needed.update(i for i in range(a,a+w*d,d) if i<45 and mask>>i&1)
                return {'mask':mask,'suffix_cap':cap,'selected_prefix':sorted(needed),
                        'denominator':den,'cost':cost,'slack':slack,'rows':rows}
    raise ValueError(val)

if __name__=='__main__':
    s=Halves(0,100)
    masks=list(map(int,(HERE/'extrema45-masks.txt').read_text().split()))
    results=[find(x,s) for x in masks]
    for a in results:
        print(a['suffix_cap'],len(a['rows']),len(a['selected_prefix']),sorted({(r[2],r[3]) for r in a['rows']}))
    (HERE/'exception-cost.json').write_text(json.dumps(results,indent=2)+'\n')
