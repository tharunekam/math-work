"""Exact hardest suffix Pareto profiles by monotone dominance."""

import argparse
from hashlib import sha256
import json
from pathlib import Path


def undominated(states):
    kept = []
    if not states:
        return kept
    dim = len(next(iter(states)))
    ordered = sorted(states, key=lambda row: (sum(x.bit_count() for x in row), row))
    if dim == 2:
        for a,b in ordered:
            if not any((x & a) == x and (y & b) == y for x,y in kept):
                kept.append((a,b))
    elif dim == 4:
        for a,b,c,d in ordered:
            if not any((x&a)==x and (y&b)==y and (z&c)==z and (v&d)==v
                       for x,y,z,v in kept):
                kept.append((a,b,c,d))
    else:
        raise ValueError(dim)
    return kept


def build(budget,width,joint):
    stride = budget+2
    column = (1 << (budget+1))-1
    full = sum(column << (p*stride) for p in range(budget+1))
    one = full ^ column
    states = [(full,one,full,one)] if joint else [(full,one)]
    for t in range(width+1):
        if joint:
            pairs = undominated(set((a,d) for a,b,c,d in states))
        else:
            singles = []
            for a in sorted({a for a,b in states},key=lambda x:(x.bit_count(),x)):
                if not any((h&a)==h for h in singles):
                    singles.append(a)
            pairs = [(a,0) for a in singles]
        yield t, len(states), pairs, stride
        children = set()
        if joint:
            for a,b,c,d in states:
                u = ((a<<stride)|(b<<1))&full
                v = ((c<<stride)|(d<<1))&full
                children.update(((a,u,v,d),(u,b,c,v)))
        else:
            for a,b in states:
                u = ((a<<stride)|(b<<1))&full
                children.update(((a,u),(u,b)))
        states = undominated(children)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('budget',type=int);ap.add_argument('width',type=int)
    ap.add_argument('output',type=Path);ap.add_argument('--joint',action='store_true')
    args=ap.parse_args()
    with args.output.open('w') as out:
        print(args.budget,args.width,int(args.joint),file=out)
        for t,states,hard,stride in build(args.budget,args.width,args.joint):
            print(t,states,len(hard),file=out)
            for a,b in hard:
                print(hex(a),hex(b),file=out)
            out.flush()
            if t%20==0:
                print('width',t,'worst states',states,'worst tests',len(hard),flush=True)


if __name__=='__main__':
    main()
