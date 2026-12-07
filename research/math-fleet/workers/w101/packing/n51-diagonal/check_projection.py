"""Independent one-axis checker. Maintain the active multiset of (end, width)
intervals, without skyline placement, future-tile fit pruning, or an orientation
symmetry reduction. At the next endpoint, replace all expiring widths exactly.
"""
from array import array
import json
from pathlib import Path

def check_projection(side,labels):
    n=len(labels)
    options=[array('Q') for _ in range(side+1)]
    def build(first,width,used,rot):
        if used: options[width].append(used | rot<<n)
        for i in range(first,n):
            k=labels[i]; bit=1<<i
            if width+k<=side: build(i+1,width+k,used|bit,rot)
            if width+k+1<=side: build(i+1,width+k+1,used|bit,rot|bit)
    build(0,0,0,0)
    full=(1<<n)-1
    calls=0
    def possible(unused,active):
        nonlocal calls
        calls+=1
        t=min(end for end,w in active)
        if t==side:
            return unused==0 and sum(w for end,w in active)==side
        need=sum(w for end,w in active if end==t)
        held=tuple((end,w) for end,w in active if end>t)
        for packed in options[need]:
            chosen=packed&full
            if chosen&unused!=chosen: continue
            add=[]; current=chosen
            while current:
                bit=current&-current; i=bit.bit_length()-1; k=labels[i]
                turned=(packed>>(n+i))&1
                end=t+k+1-turned
                if end>side:break
                add.append((end,k+turned));current-=bit
            if not current and possible(unused^chosen,held+tuple(add)): return True
        return False
    outcome=possible(full,((0,side),))
    return dict(found=outcome,visited=calls,initial=len(options[side]),
                orientations="both for every tile",discarded_future_placements=False)

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('certificate',type=Path)
    d=json.loads(p.parse_args().certificate.read_text())
    print(json.dumps(check_projection(d['complement_side'],d['complement_labels'])))
