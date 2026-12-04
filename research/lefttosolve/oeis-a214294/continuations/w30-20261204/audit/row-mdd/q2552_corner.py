"""Enumerate all low-corner two-hole profiles from open geometric square restrictions."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from row_mdd import Relation
from certify_caps import packet
import json,sys,time,zlib,hashlib
def run():
    start=time.monotonic();pairs=list(combinations(range(256),2));active=pairs
    history=[];d=Relation(1);d.frontier_ids={0}
    for n in range(1,18):
        d.h=n;d.zero=1
        for l in range(1,n+3):d.zero=d.mk(l,(d.zero,0,0,0))
        d.frontier_ids.add(d.zero)
        @lru_cache(None)
        def viable(holes):
            t=[(1<<n)-1]*n
            for i in holes:t[i%16]&=~(1<<(i//16))
            s=d.zero
            for x in t:
                s=d.step(s,x,False)
                if not s:break
            return s!=0
        kept=[];parts=set()
        for p in active:
            sub=tuple(i for i in p if i//16<n and i%16<n)
            if viable(sub):
                kept.append(p);parts.add(sub)
        active=kept;row=dict(side=n,candidates=len(active),projected=len(parts),unique_tests=viable.cache_info().currsize)
        if len(parts)<=32:row['patterns']=sorted(parts)
        history.append(row);print(json.dumps(row),flush=True)
    assert active==[(0,2),(0,32),(3,50),(35,48)]
    ns,ed=packet(d);wire=ns+ed
    data=dict(total=len(pairs),pairs=active,history=history,nodes=len(d.retained()),transitions=len(d.frontier_caches),
              combined_bytes=len(wire),compressed_bytes=len(zlib.compress(wire,9)),seconds=time.monotonic()-start)
    Path(sys.argv[1]).write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps({k:v for k,v in data.items() if k!='history'}))
if __name__=='__main__':run()
