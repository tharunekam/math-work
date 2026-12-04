"""Select disjoint optimized progressions on maximal intervals with exactly constant eligible shifts."""
import json,math,bisect
from pathlib import Path
import numpy as np
from verify_candidate import sums
lo,hi=50_000_000_000_001,1_200_000_000_000_000
step=40072026
qbase=1938
phi=step
for p in (2,3,17,19,23,29,31):phi=phi//p*(p-1)
old=json.loads(Path('ranked-exact-cells.json').read_text())
used={e['r'] for e in old['leaders'][:16]}
bad={(1,8),(2,8),(1,3)}
shift=sums(hi)
boundaries=sorted({lo,hi+1}|{x+3 for x in shift if lo<x+3<=hi})
cells=[]
for low,stop in zip(boundaries,boundaries[1:]):
    end=stop-1
    if end-low+1<5_000_000_000_000:continue
    mid=(low+end)/2
    counts=np.zeros((23,29,31),dtype='int64');weights=counts.copy()
    eligible=bisect.bisect_right(shift,low-3)
    assert eligible==bisect.bisect_right(shift,end-3)
    for x in shift[:eligible]:
        if math.gcd(1921-x,qbase)!=1:continue
        key=(x%23,x%29,x%31)
        counts[key]+=1
        weights[key]+=round(64*math.log(mid)/math.log(mid-x))
    def left(a):
        return (a.sum()-a.sum(axis=(1,2))[:,None,None]-a.sum(axis=(0,2))[None,:,None]
                -a.sum(axis=(0,1))[None,None,:]+a.sum(axis=2)[:,:,None]+a.sum(axis=1)[:,None,:]
                +a.sum(axis=0)[None,:,:]-a)
    c,w=left(counts),left(weights)
    leaders=[]
    for flat in np.argsort(w,axis=None,kind='stable'):
        s,b,j=map(int,np.unravel_index(flat,w.shape))
        if (b,j) in bad:continue
        r=1921+qbase*((b-1921)*pow(qbase,-1,29)%29)
        r+=qbase*29*((j-r)*pow(qbase*29,-1,31)%31)
        r+=1742262*((s-r)*pow(1742262,-1,23)%23)
        if r in used:continue
        val=int(w[s,b,j])
        num=(end-(low+(r-low)%step))//step+1
        leaders.append({'lo':low,'hi':end,'plateau_eligible_shifts':eligible,'residue':r,'p23':s,'p29':b,'p31':j,
                        'raw_survivors':int(c[s,b,j]),'weight64':val,'predicted_prime_count':val/64*(step/phi)/math.log(mid),
                        'n':num})
        if len(leaders)==12:break
    cells+=leaders
cells.sort(key=lambda d:(d['predicted_prime_count'],d['lo'],d['residue']))
print(json.dumps({'modulus':step,'plateau_min_width':5_000_000_000_000,'all_plateaus_in_domain':len(boundaries)-1,
                  'screened_plateaus':len(cells)//12,'max_cells_per_plateau':12,'excluded_whole_interval_residues':sorted(used),
                  'excluded_parent_pairs':sorted(bad),'leaders':cells},separators=(',',':')))
