#!/usr/bin/env python3
"""Exact finite graph search for H^p(X)=X and long black-time survival.

A found witness is checked directly using F and is independent of the
completeness argument for the graph census. No root theorem is claimed.
"""
from collections import deque
import json
from pathlib import Path


def f(x):
    return (x>>1) ^ (x | (x<<1))


def ret(x):
    return f(f(x))


def h(x):
    return ret(x)>>2


def hpow(x,p):
    for _ in range(p): x=h(x)
    return x


def search(p,K=6):
    width=4*p
    size=1<<width
    reverse=[[] for _ in range(size)]
    for s in range(size):
        bit=(s^hpow(s,p))&1
        nxt=(s>>1)|(bit<<(width-1))
        reverse[nxt].append(s)
    values={0:0}
    queue=deque([0])
    while queue:
        t=queue.popleft()
        for s in reverse[t]:
            if s not in values:
                values[s]=(values[t]<<1)|(s&1)
                queue.append(s)
    successes=[]
    best=(-1,0,[])
    for s,x in values.items():
        assert x%size==s and hpow(x,p)==x
        if x&1==0: continue
        orbit=[x]
        # A witness only requires p+K-1 successful returns. Inspect some extra
        # returns to report useful finite mortality behavior when no witness.
        for _ in range(p+K+20):
            orbit.append(ret(orbit[-1]))
            if orbit[-1]&1==0:break
        survived=sum(1 for z in orbit[1:] if z&1)
        if survived>best[0]:best=(survived,x,orbit)
        if survived>=p+K-1:
            y=x
            for _ in range(p):y=ret(y)
            assert y>>(2*p)==x
            successes.append(dict(x=str(x),return_block=p,required_returns=p+K-1,
                                  successful_returns=survived,
                                  orbit=[str(z) for z in orbit],
                                  extension_prefix=str(y%(1<<(2*p)))))
    return dict(p=p,K=K,window_bits=width,graph_states=size,
                finite_profiles=len(values),max_profile_bits=max(x.bit_length() for x in values.values()),
                best_successful_returns=best[0],best_x=str(best[1]),
                best_orbit=[str(z) for z in best[2]],
                witness_count=len(successes),witnesses=successes[:10],
                scope='Exact search for a specified prefix-extension mechanism; no Q01 assertion.')


def main():
    rows=[]
    for p in (2,4):
        row=search(p)
        rows.append(row)
        print(json.dumps(row),flush=True)
    Path(__file__).with_name('long-prefix-cycles-v1.json').write_text(json.dumps(rows,indent=2)+'\n')


if __name__=='__main__': main()
