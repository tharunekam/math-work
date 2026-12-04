"""Check eight occupancy-only charts; every nonlisted pair misses one such forced set."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys,hashlib,json,time,zlib
from forced_corner import TRANSVERSALS
from plane_codec import dec

def main():
    packet,out=map(Path,sys.argv[1:]);started=time.monotonic()
    raw=zlib.decompress(packet.read_bytes());nodes,level,roots=dec(raw,'plane')
    assert len(roots)==360
    feasible=[p for p in combinations(range(256),2) if all(set(p)&set(t) for t in TRANSVERSALS)]
    geometry=[]
    for a in (0,2):
        for b in (0,2):
            geometry.append(tuple(sum(1<<c for c in range(3) if r==a or c==b) for r in range(3)))
    @lru_cache(None)
    def choices(q,inside,i):
        ans=set()
        for x,y,z in ([(0,0,0)]+geometry if inside else [(0,0,0)]):
            low,high=q%8,q//8
            if low&x or high&y:continue
            g=low|x;u,v=i%2,i//2
            if u&(g&1) or v&(g>>1&1):continue
            paid=int(inside and not(u|(g&1)))
            ans.add(((v|(g>>1&1))+2*(g>>2),(high|y)+8*z,paid))
        return tuple(ans)
    @lru_cache(None)
    def covers(a,b,q,debt,forced):
        if not a or debt<0:return True
        if a==1:return q!=0 or debt!=0 or b==1
        for i,c in enumerate(nodes[a]):
            if c:
                for out,n,cost in choices(q,level[a]>2,i):
                    if forced%2 and cost:continue
                    if not covers(c,nodes[b][out] if b else 0,n,debt-cost,forced//2):return False
        return True
    visited=set();total=0
    for e,ts in enumerate(TRANSVERSALS):
        F=[roots[e*45+j:e*45+j+3] for j in range(0,45,3)]
        assert all(a==0 or level[a]==16 for row in F for a in row)
        v=F[0][0]
        for _ in range(16):
            assert v>1 and nodes[v][1:]==(0,0,0);v=nodes[v][0]
        assert v==1 and F[0][1:]==[0,0] and F[-1]==[0,0,0]
        for j in range(14):
            fs=sum(1<<(i//16) for i in ts if i%16==j)
            for used in range(3):
                for extra in range(3-used):
                    k=(F[j][used],F[j+1][used+extra],0,extra,fs)
                    assert covers(*k);total+=1;visited.add(k)
    assert feasible==[(0,2),(0,32),(3,50),(35,48)]
    report=dict(side=14,clauses=TRANSVERSALS,nodes=len(nodes)-2,all_inclusions=total,
                distinct_inclusions=len(visited),recursive_keys=covers.cache_info().currsize,
                pairs=feasible,compressed=packet.stat().st_size,sha256=hashlib.sha256(packet.read_bytes()).hexdigest(),
                seconds=time.monotonic()-started)
    out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
if __name__=='__main__':main()
