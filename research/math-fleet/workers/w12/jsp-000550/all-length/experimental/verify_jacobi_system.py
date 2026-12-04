#!/usr/bin/env python3
"""Enumerate all relevant 2,3 signatures of length five and solve both coupled Jacobi systems."""
import hashlib
import json
import math
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path

import jacobi_cells as jc

def linear_solution(rows):
    pivots={}
    for row in rows:
        while row>1 and row.bit_length() in pivots:
            row^=pivots[row.bit_length()]
        if row==1:return None
        if row:pivots[row.bit_length()]=row
    x=0
    for key,row in sorted(pivots.items()):
        if (((row>>1)&x).bit_count()^row)&1:
            x|=1<<(key-2)
    assert all((((row>>1)&x).bit_count()^row)&1==0 for row in rows)
    return x

PAIR={pair:n for n,pair in enumerate(combinations(range(25),2))}

def second_system(lo,hi,chars):
    def small(e,t):
        return (chars[e]&jc.smooth_code(t)).bit_count()%2
    rows=[]
    for e in range(25):
        i,j=divmod(e,5)
        def impose(nodes,value):
            bits=0
            for f in nodes:
                if e<f:
                    bits^=1<<PAIR[e,f]
                else:
                    bits^=1<<PAIR[f,e]
                    value^=chars[e]&chars[f]&1
            rows.append((bits<<1)|value)
        for r in range(5):
            if r!=i:
                impose(range(5*r,5*r+5),small(e,(r-i)*lo['s'][r]))
        for h in range(5):
            if h!=j:
                impose(range(h,25,5),small(e,(h-j)*hi['s'][h]))
    return rows

def main():
    representatives={}
    for n in range(512*81):
        b=jc.block(n)
        if b['maxe'][0]>6 or b['maxe'][1]>3:continue
        key=(b['maxe'],b['ve'],tuple(jc.smooth_code(s) for s in b['s']),tuple(b['chi']))
        representatives.setdefault(key,b)
    groups=defaultdict(list)
    for b in representatives.values():
        t=0
        for v in b['chi']: t^=v
        groups[b['maxe'],t].append(b)
    cases=Counter(); failures=[]; probes=[]
    for values in groups.values():
        for lo in values:
            for hi in values:
                rat=jc.ratios(lo,hi)
                if not rat:continue
                a,b=rat
                x=linear_solution(jc.system(a,b,lo,hi))
                if x is None:
                    failures.append([a,b,lo['start'],hi['start'],'character'])
                    continue
                chars=[(x>>(3*e))&7 for e in range(25)]
                y=linear_solution(second_system(lo,hi,chars))
                if y is None:
                    failures.append([a,b,lo['start'],hi['start'],'pair_symbols'])
                    continue
                key=f'{b}/{a}'
                if cases[key]==0: probes.append(dict(a=a,b=b,n=lo['start'],m=hi['start'],packet_chars=chars,pair_bits=hex(y)))
                cases[key]+=1
    sources=[Path(__file__),Path(jc.__file__)]
    print(json.dumps(dict(source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
        finite_local_representatives=len(representatives),all_signature_pairs_before_positive_ratio_filter=sum(len(v)**2 for v in groups.values()),
        feasible_two_stage_systems=dict(cases),failures=failures,one_solution_per_ratio=probes),indent=2))
if __name__=='__main__':main()
