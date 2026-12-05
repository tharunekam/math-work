"""Detect a proved finite p/2p return and the exact onset of its arrival prefix."""
from bisect import bisect_right
import json
from time import monotonic
from pathlib import Path

def first_bit(x):
    return (x & -x).bit_length()-1

def measure(p,width,max_t):
    mask=(1<<width)-1
    size=2*p+1
    ring=[0]*size
    row=1
    previous=-1
    threshold=0
    changes=[]
    checked=0
    for actual_t in range(max_t+2*p+1):
        ring[actual_t%size]=row
        if actual_t>=2*p:
            t=actual_t-2*p
            a=ring[t%size];b=ring[(t+p)%size]
            ab=a^b
            if not ab:
                return {"spacing":p,"width":width,"height":t,"result":"no disagreement inside window"}
            g=first_bit(ab)
            assert previous <= g
            if g!=previous:
                if previous>=0:
                    threshold=max(threshold,t-previous)
                changes.append((t,g));previous=g
            ac=a^row
            if (ac & ((1<<(g+1))-1))==0:
                # No p-return at this coordinate is possible later: at time t the
                # width-(g+1) row has a permanent 2p-cycle with opposite p-phases.
                # Widths through g−1 do return. The first possible western distance
                # follows from T(j) <= d+j for each j<g.
                ts=[s for s,j in changes]
                def gap(u):return changes[bisect_right(ts,u)-1][1]
                def first(d):
                    for r in range(g+1):
                        if gap(d+r)<=r:
                            assert gap(d+r)==r
                            return r
                    raise AssertionError("a disagreement must be observed")
                assert first(threshold)==g
                preceding=first(threshold-1) if threshold else None
                assert preceding is None or preceding<g
                return {"spacing":p,"first_escaping_diagonal":g,"earliest_2p_cycle_time":t,
                    "earliest_arrival_plateau_distance":threshold,
                    "preceding_distance_first_age":preceding,
                    "distinct_frontier_positions":len(changes),"width_tested":width,
                    "first_period_pair_hamming_low":(ab&((1<<(g+1))-1)).bit_count(),
                    "first_doubled_pair_hamming_low":(ac&((1<<(g+1))-1)).bit_count()}
        row=((row<<2)^((row<<1)|row))&mask
    return {"spacing":p,"width":width,"height":max_t,"last_frontier":previous,"result":"inconclusive at cap"}

if __name__=="__main__":
    target=Path(__file__).with_name("frontier-experiments.json")
    results=[]
    for p,w,t in [(1,8,20),(2,16,100),(4,64,200),(8,512,900),(16,20000,30000),(32,110000,170000),(64,360000,540000)]:
        wall=monotonic()
        r=measure(p,w,t)
        results.append(r);target.write_text(json.dumps(results,indent=2)+"\n")
        print(p,r,round(monotonic()-wall,1),flush=True)
