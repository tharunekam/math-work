#!/usr/bin/env python3
"""Exact constrained-left-origin reachability, not full Rule30 reachability.

State (X,c). For c=0, X'=F0(X), c' arbitrary. For c=1,
X'=F1(X), c'=1-(X&1). Start (0,1). The first injection starts
bit-length growth, and a positive integer gains one bit per step.

For fixed output Y, previous boundary c, and low input bit a, every
higher input bit is uniquely reconstructed by left permutivity:
x[j+1] = y[j] xor (x[j] or x[j-1]), with x[-1]=c.
Thus each target pair has at most three predecessor pairs.
"""
from collections import defaultdict
import json
from pathlib import Path

WITNESS = 1040339709325262448634734442822280035


def f(x,c=0):
    return (x>>1)^(x|((x<<1)|c))


def forward(x,c):
    y=f(x,c)
    return [(y,0),(y,1)] if c==0 else [(y,1-(x&1))]


def inverse_bits(y,c,a):
    m=y.bit_length()
    right=c; current=a; x=a
    for j in range(m+1):
        left=((y>>j)&1)^(current|right)
        x |= left<<(j+1)
        right,current=current,left
    return x


def predecessors(y,next_c):
    if y==0:
        return [(0,0)]
    m=y.bit_length()
    out=[]
    for c,a in [(0,0),(0,1),(1,1-next_c)]:
        x=inverse_bits(y,c,a)
        if x.bit_length()!=m-1:continue
        if (y,next_c) in forward(x,c):out.append((x,c))
    return sorted(set(out))


def verify_inverse_small(bits=11):
    expected=defaultdict(set)
    for x in range(1<<bits):
        for c in (0,1):
            for y,nc in forward(x,c):expected[y,nc].add((x,c))
    for y in range(1<<(bits+1)):
        for c in(0,1):
            assert set(predecessors(y,c))==expected[y,c],(y,c)
    return dict(input_bits=bits,output_pairs_checked=1<<(bits+2),passed=True)


def search(target_c=1,node_limit=200000):
    target=(WITNESS,target_c)
    level={target};child={};levels=[];edges=[];total=0
    for age in range(WITNESS.bit_length(),-1,-1):
        levels.append(dict(age=age,states=len(level)))
        print(json.dumps(levels[-1]),flush=True)
        total+=len(level)
        if not level:
            return dict(target_center=target_c,status='UNREACHABLE',levels=levels,
                        total_states=total,first_empty_age=age,
                        predecessor_dag=edges)
        if (0,1) in level:
            path=[(0,1)]
            while path[-1]!=target:path.append(child[path[-1]])
            assert len(path)==121
            assert all(path[j+1] in forward(*path[j]) for j in range(120))
            return dict(target_center=target_c,status='REACHABLE_RELAXATION',
                        levels=levels,total_states=total,
                        path=[dict(x=str(x),center=c) for x,c in path])
        if total>node_limit:
            return dict(target_center=target_c,status='NODE_LIMIT_NO_CONCLUSION',
                        levels=levels,total_states=total)
        nxt=set()
        for y,nc in sorted(level):
            ps=predecessors(y,nc)
            edges.append(dict(age=age,x=str(y),center=nc,
                              predecessors=[dict(x=str(x),center=c) for x,c in ps]))
            for pred in ps:
                child.setdefault(pred,(y,nc));nxt.add(pred)
        level=nxt
    return dict(target_center=target_c,status='UNREACHABLE',levels=levels,
                total_states=total,predecessor_dag=edges)


def main():
    verification=verify_inverse_small()
    results=[]
    for c in (1,0):
        print('target_center',c,flush=True)
        results.append(search(c))
    out=dict(seed=str(WITNESS),forced_age=120,inverse_validation=verification,
             results=results,scope='Constrained left-origin relaxation only. '
             'No equivalence with the full one-black-seed spacetime is asserted.')
    path=Path(__file__).with_name('origin-reachability-v1.json')
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'file':str(path),'bytes':path.stat().st_size,
                      'statuses':[x['status'] for x in results]}),flush=True)


if __name__=='__main__':main()
