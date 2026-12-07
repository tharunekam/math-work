"""Eliminate all initial second tracks for a fixed lag, through consecutive bit positions."""
from pathlib import Path
import argparse,json
def integrate(g,mask,shifts):
    h=(g<<1)&mask
    for j in shifts:h^=(h<<j)&mask
    return h
def search(d,levels,limit):
    mask=(1<<d)-1
    shifts=[1<<j for j in range((d-1).bit_length())]
    row={(0,mask)};nums=[1]
    for w in range(1,levels+1):
        nxt=set()
        for a,b in row:
            charge=a|b
            if charge.bit_count()%2:continue
            aa=integrate(charge,mask,shifts)
            after=aa^charge
            bb=integrate(after|b,mask,shifts)
            nxt.add((aa,bb));nxt.add((aa,bb^mask))
            if len(nxt)>limit: return {'lag':d,'status':'unresolved_limit','width':w,'counts':nums}
        nums.append(len(nxt))
        if not nxt:return {'lag':d,'status':'impossible','width':w,'counts':nums}
        if nxt==row:return {'lag':d,'status':'reachable_fixed_set','width':w,'counts':nums}
        row=nxt
    return {'lag':d,'status':'unresolved_depth','width':levels,'counts':nums}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('output',type=Path);p.add_argument('lags',nargs='+',type=int);p.add_argument('--levels',type=int,default=180);p.add_argument('--limit',type=int,default=5000)
    v=p.parse_args();res=[]
    for d in v.lags:
        z=search(d,v.levels,v.limit);res.append(z);print(d,z['status'],z['width'],max(z['counts']),flush=True)
        v.output.write_text(json.dumps(res,indent=2)+'\n')
