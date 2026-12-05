"""Search exact space-time periodic extensions of a wall of period p.

The deterministic sideways map on temporal column pairs has an infinite
chain to the east precisely when the starting pair belongs to a cycle.
This tests time period p only and imposes no temporal transient.
"""
import json
import sys


def study(wall):
    p=len(wall); n=1<<p; mask=n-1
    def shift(v):return v>>1|(v&1)<<(p-1)
    def west(pair):
        x,y=divmod(pair,n)
        prev=shift(x)^(x|y)
        return prev*n+x
    wallbits=sum(int(c)<<i for i,c in enumerate(wall))
    cyclic=set();acyclic=set()
    records=[]
    live_candidates=0
    def candidates():
        # At a black east tick, the wall fixes the next bit of that column.
        def build(k, v):
            if k==p:
                if not (v & ~(shift(v)^wallbits)): yield v
                return
            opts=(1-int(wall[k-1]),) if (v>>(k-1))&1 else (0,1)
            for choice in opts: yield from build(k+1,v|(choice<<k))
        yield from build(1,0)
        yield from build(1,1)
    for east in candidates():
        live_candidates+=1
        start=wallbits*n+east
        u=start
        path=[];seen={}
        while u not in cyclic and u not in acyclic and u not in seen:
            seen[u]=len(path)
            path.append(u)
            u=west(u)
        if u in seen:
            k=seen[u]
            cyclic.update(path[k:])
            acyclic.update(path[:k])
        else:
            acyclic.update(path)
        if start in cyclic:
            cycle=[start];v=west(start)
            while v!=start:
                cycle.append(v)
                v=west(v)
            records.append(dict(east=east, east_word=''.join(str(east>>i&1) for i in range(p)),
                    spatial_period=len(cycle),westward_columns=[x//n for x in cycle]))
    return dict(wall=wall,candidates=live_candidates,distinct_states=len(cyclic)+len(acyclic),
                recurrent_pairs=records)


if __name__=='__main__':
    print(json.dumps(study(sys.argv[1]),indent=2))
