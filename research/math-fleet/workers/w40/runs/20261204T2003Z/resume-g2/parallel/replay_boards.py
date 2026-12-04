"""Replay all full DPLL paths in parallel by propagating bitsets of leaf ordinals.

Each bit tracks one leaf. A positive bit in known[l] certifies that the signed
literal l must hold on that leaf. For a CNF clause, intersect the complements
(other literals' known-false sets) and force the remaining literal on all rows
in that intersection. A row with a variable forced both ways is refuted.
"""
import argparse
import hashlib
import json
from pathlib import Path
import time

def initial_columns(tree, variables):
    values = list(map(int, tree.read_text().split()))
    count = values.count(0)
    columns = [bytearray((count+7)//8) for _ in range(2*variables)]
    cursor = leaf = 0
    def set_range(bits, start, stop):
        while start < stop and start%8:
            bits[start//8] |= 1 << (start%8)
            start += 1
        if stop//8 > start//8:
            bits[start//8:stop//8] = b'\xff'*(stop//8-start//8)
            start=stop-stop%8
        while start < stop:
            bits[start//8] |= 1 << (start%8)
            start += 1
    def walk():
        nonlocal cursor,leaf
        v=values[cursor]; cursor+=1
        if v == 0:
            leaf+=1
            return
        if not 1 <= v <= variables:
            raise ValueError('Expected a normalized positive-first decision tree')
        start=leaf
        walk()
        mid=leaf
        walk()
        set_range(columns[2*(v-1)+1],start,mid)
        set_range(columns[2*(v-1)],mid,leaf)
    walk()
    if leaf != count or cursor != len(values):
        raise ValueError('Incomplete or trailing tree')
    return count,[int.from_bytes(c,'little') for c in columns]

def replay(cnf,tree):
    start=time.monotonic()
    header,*rows=cnf.read_text().splitlines()
    _,_,variables,expected=header.split()
    variables=int(variables)
    clauses=[]
    for row in rows:
        lits=list(map(int,row.split()))
        assert lits.pop()==0 and lits and all(1<=abs(l)<=variables for l in lits)
        clauses.append(tuple(2*(abs(l)-1)+(l>0) for l in lits))
    assert len(clauses)==int(expected)
    leaves,known=initial_columns(tree,variables)
    all_rows=(1<<leaves)-1
    for c in clauses:
        if len(c)==1:
            known[c[0]]=all_rows
    remaining=all_rows
    prefix_counts=[]
    while remaining:
        old=known.copy()
        for c in clauses:
            if len(c)==1:
                continue
            if len(c)==2:
                x,y=c
                known[x] |= known[y^1]
                known[y] |= known[x^1]
            elif len(c)==3:
                x,y,z=c
                fx,fy,fz=known[x^1],known[y^1],known[z^1]
                known[x]|=fy&fz
                known[y]|=fx&fz
                known[z]|=fx&fy
            elif len(c)==4:
                x,y,z,w=c
                fx,fy,fz,fw=known[x^1],known[y^1],known[z^1],known[w^1]
                xy=fx&fy;zw=fz&fw
                known[x]|=fy&zw
                known[y]|=fx&zw
                known[z]|=fw&xy
                known[w]|=fz&xy
            else:
                raise ValueError('Clause width exceeds four')
        closed=0
        for j in range(0,len(known),2):
            closed|=known[j]&known[j+1]
        remaining &= ~closed
        prefix_counts.append(leaves-remaining.bit_count())
        if remaining and known==old:
            raise ValueError(f'{remaining.bit_count()} rows survive at fixed point')
    return dict(cnf_sha256=hashlib.sha256(cnf.read_bytes()).hexdigest(),
                positive_tree_sha256=hashlib.sha256(tree.read_bytes()).hexdigest(),
                clauses=len(clauses),variables=variables,leaves=leaves,
                cumulative_refuted=prefix_counts,elapsed_seconds=round(time.monotonic()-start,2))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('cnf',type=Path);p.add_argument('tree',type=Path)
    args=p.parse_args()
    print(json.dumps(replay(args.cnf,args.tree),indent=2))
