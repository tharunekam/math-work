#!/usr/bin/env python3
"""Exact existential projection of the saved cap-3 slice, using a finite-state scan."""
from pathlib import Path
from hashlib import sha256
from math import comb
from functools import lru_cache
import json,tarfile
ROOT=Path(__file__).resolve().parents[1]
CNF_SHA='7d5c1d906c5c7a182821534c47fc328ffa2ba27d4eaa4f2d187df9b41cf47839'
def require(ok,msg):
    if not ok: raise ValueError(msg)
def bit(mask,index): return bool((mask >> index)&1)
def threshold(count): return (1<<count)-1
@lru_cache(None)
def choices(signature,old,hole):
    # Local variable zero is the hole. 1..3 are the previous flags, 4..6 the new flags.
    return tuple(new for new in range(8) if all(any(
        ((hole,bit(old,0),bit(old,1),bit(old,2),bit(new,0),bit(new,1),bit(new,2))[var] == pos)
        for var,pos in clause) for clause in signature))
def advance(reachable,signature):
    return {(min(4,count+int(hole)),new) for count,old in reachable for hole in (False,True)
            for new in choices(signature,old,hole)}
def verify():
    with tarfile.open(ROOT/'c3333-catalog-review/certificate-bundle.tar.gz','r:gz') as archive:
        member=archive.getmember('catalog-proof.cnf')
        require(member.size==722828 and member.isfile(),'unexpected CNF member')
        data=archive.extractfile(member).read()
    require(sha256(data).hexdigest()==CNF_SHA,'wrong original catalog CNF')
    lines=data.splitlines(keepends=True)
    require(len(lines)==56520 and lines[0]==b'p cnf 2308 56519\n','DIMACS header')
    # Clause numbers are 1-based, so index 1 is the first clause after the header.
    first,last=53841,55857
    raw=lines[first:last+1]; rows=[tuple(map(int,row.split())) for row in raw]
    require(all(r[-1]==0 and 0 not in r[:-1] for r in rows),'invalid saved clause')
    cursor=0; reachable={(0,0)}; signatures={}; shape_checks=0; witnessed=0
    for stage in range(289):
        h=1153+stage; head=1442+3*stage
        frag=rows[cursor:cursor+(7 if stage else 1)];cursor+=len(frag)
        expected=[(-h,head)]
        remap={h:0,**{head+j:4+j for j in range(3)}}
        if stage:
            remap.update({head-3+j:1+j for j in range(3)})
            expected.extend((-(head-3+j),head+j) for j in range(3))
            expected.extend((-h,-(head-3+j-1),head+j) for j in (1,2))
            expected.append((-h,-(head-1)))
        require([r[:-1] for r in frag]==expected,'actual saved rows differ at stage '+str(stage))
        sig=tuple(tuple((remap[abs(i)],i>0) for i in r[:-1]) for r in frag)
        signatures[sig]=signatures.get(sig,0)+1
        # Every next bit keeping the count <=3 admits this canonical extension:
        # new flag j is true iff the inclusive prefix count is at least j+1.
        for count in range(min(stage,3)+1):
            for hole in (False,True):
                if count+int(hole)>3:continue
                require(threshold(count+int(hole)) in choices(sig,threshold(count),hole),'constructive witness')
                witnessed+=1
        before=reachable
        reachable=advance(before,sig)
        require(not any(c==4 for c,_ in reachable),'a four-hole input was accepted')
        require({c for c,_ in reachable}==set(range(min(stage+1,3)+1)),'lost reachable count')
        shape_checks+=len(frag)
    require(cursor==len(rows)==shape_checks==2017,'slice coverage')
    require(sorted(signatures.values())==[1,288],'unexpected adjacency patterns')
    # Sensitivity check: removing precisely the last overflow exclusion admits four true bits.
    require(any(c==4 for c,m in advance(before,sig[:-1])),'missing-overflow mutation escaped detection')
    return dict(kind='exhaustive_finite_state_projection_of_actual_saved_counter_clauses',
        cnf_sha256=CNF_SHA,one_based_clause_range=[first,last],saved_slice_sha256=sha256(b''.join(raw)).hexdigest(),
        clauses=shape_checks,hole_ids=[1153,1441],auxiliary_ids=[1442,2308],stages=289,
        repeated_seven_clause_stages=288,flags_per_stage=3,local_auxiliary_masks=8,
        count_classes=['0','1','2','3','4 or more'],final_reachable_pairs=sorted([c,m] for c,m in reachable),
        final_possible_counts=sorted({c for c,_ in reachable}),
        prefix_witness_steps_checked=witnessed,
        distinct_admitted_hole_vectors_by_weight=[comb(289,i) for i in range(4)],
        admitted_hole_vectors=sum(comb(289,i) for i in range(4)),
        countermodel_if_last_overflow_clause_removed=True,
        result='A 289-bit hole vector has an extension to all 867 counter bits satisfying exactly the 2,017 saved rows iff its weight is at most three. A canonical extension sets each of the three flags by the inclusive prefix count.',
        verification='Exhaustive finite-state Python replay over the actual saved clauses. No Lean kernel verdict or full catalog/C3333 target proof is claimed.',
        official_checked=False,full_root_accepted=False,publication_ready=False)
if __name__=='__main__': print(json.dumps(verify(),indent=2))
