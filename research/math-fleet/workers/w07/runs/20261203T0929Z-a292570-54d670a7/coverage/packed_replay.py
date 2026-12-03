"""Replay all 30,240 low-digit order rows with independent-guard bit lanes."""
from pathlib import Path
from itertools import combinations, permutations
import json,time
root=Path(__file__).resolve().parent
data=json.loads((root.parent/'generator'/'adjacency.json').read_text())
edge,start,finish=data['edge'],data['start'],data['end']
k=1784
A=1<<k
B=A*2
def lanes(hs):
    r=0;h=0
    for x in hs:
        assert x<A
        h=(h << (k+1))+x;r=(r << (k+1))+1
    return r,h
def broadcast(x,n):
    if n == 0:return 0
    h=n//2
    low=broadcast(x,h)
    both=(low << (h*(k+1))) + low
    return (both << (k+1)) + x if n%2 else both
start_time=time.monotonic()
rows=0;inputs=0;max_width=0
for lo in combinations(range(10),5):
    hi=sorted(set(range(10))-set(lo))
    for lastlow in lo:
        hs=[]
        for f,g,h,i,j in permutations(hi):
            if j:hs.append(edge[lastlow][f]&edge[f][g]&edge[g][h]&edge[h][i]&edge[i][j]&finish[j])
        r,hpacked=lanes(hs)
        marker=r<<k;offset=marker-r
        for a,b,c,d in permutations(set(lo)-{lastlow}):
            p=start[a]&edge[a][b]&edge[b][c]&edge[c][d]&edge[d][lastlow]
            assert (((broadcast(p,len(hs)) & hpacked) + offset) & marker) == marker
            rows+=1;inputs+=len(hs)
        max_width=max(max_width,len(hs)*(k+1))
assert (rows,inputs)==(30240,3265920)
print(json.dumps(dict(rows=rows,eligible_inputs=inputs,bits_per_lane=k+1,
                 max_batch_bits=max_width,seconds=round(time.monotonic()-start_time,4)),indent=2))
