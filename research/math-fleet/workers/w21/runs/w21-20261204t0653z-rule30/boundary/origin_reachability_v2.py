#!/usr/bin/env python3
"""Constrained-origin forward reachability pruned by exact high-bit transport.

J(x)=F0(x)>>1 depends only on right shifts and commutes with right shifts.
Every injection at the low bit disappears when a later row is shifted by
the elapsed time. Hence X_T>>(T-k)=J^(T-k)(X_k), regardless of future
controls. This is a necessary origin invariant, and at k=T it is exact.
"""
import hashlib
import json
from pathlib import Path

TARGET=1040339709325262448634734442822280035
AGE=120


def f(x,c=0):return (x>>1)^(x|((x<<1)|c))
def j(x):return (x>>2)^((x>>1)|x)


def jp(x,n):
    for _ in range(n):x=j(x)
    return x


def successors(x,c):
    y=f(x,c)
    return [(y,0),(y,1)] if c==0 else [(y,1-(x&1))]


def main():
    # Keep one control history for each reached pair; histories are integers
    # whose bit k is c_k. The fixed initial center is c_0=1.
    layer={(0,1):1}
    counts=[]
    status='UNDETERMINED'
    for k in range(1,AGE+1):
        remaining=AGE-k;wanted=TARGET>>remaining
        nxt={};rejected=0
        for (x,c),history in layer.items():
            for y,nc in successors(x,c):
                if jp(y,remaining)==wanted:
                    nxt.setdefault((y,nc),history|(nc<<k))
                else:rejected+=1
        counts.append(dict(age=k,states=len(nxt),rejected_transitions=rejected))
        print(json.dumps(counts[-1]),flush=True)
        layer=nxt
        if not layer:
            status='UNREACHABLE_RELAXATION_BY_EXACT_FORWARD_PRUNING'
            break
        if len(layer)>200000:
            status='NODE_LIMIT_NO_CONCLUSION'
            break
    out=dict(target=str(TARGET),forced_age=AGE,layer_counts=counts,status=status,
             scope='Left-origin relaxation only, not the actual complete Rule30 spacetime.')
    if len(counts)==AGE:
        certs=[]
        for final_c in (1,0):
            if (TARGET,final_c) not in layer:continue
            history=layer[TARGET,final_c]
            controls=[(history>>k)&1 for k in range(AGE+1)]
            x=0;states=[x]
            for k in range(AGE):
                assert (f(x,controls[k]),controls[k+1]) in successors(x,controls[k])
                x=f(x,controls[k]);states.append(x)
            assert x==TARGET
            certs.append(dict(final_center=final_c,center_word=''.join(map(str,controls)),
                              states=[str(v) for v in states]))
        out['certificates']=certs
        out['status']='REACHABLE_RELAXATION' if certs else 'UNREACHABLE_RELAXATION'
    path=Path(__file__).with_name('origin-reachability-v2.json')
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'status':out['status'],'bytes':path.stat().st_size,
                      'sha256':hashlib.sha256(path.read_bytes()).hexdigest()}),flush=True)


if __name__=='__main__':main()
