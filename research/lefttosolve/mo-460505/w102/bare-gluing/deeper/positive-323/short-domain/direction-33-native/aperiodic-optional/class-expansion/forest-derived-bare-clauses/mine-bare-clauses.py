#!/usr/bin/env python3
"""Minimize signed hypotheses in stored positive capacity leaves, starting from three actual points."""
import argparse
import hashlib
import itertools
import json
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

N=2187
def small(x,y):
    return (x%3+y%3)%3+3*small(x//3,y//3) if x or y else 0
lo=[[small(x,y) for y in range(81)] for x in range(81)]
hi=[[81*small(x,y) for y in range(27)] for x in range(27)]
def add(x,y):
    return lo[x%81][y%81]+hi[x//81][y//81]
neg=[add(x,x) for x in range(N)]
rep=[min(x,neg[x]) for x in range(N)]
def sub(x,y):
    return add(x,neg[y])
@lru_cache(None)
def axes(d,t):
    if not 0<d<N or rep[d]!=d or not 0<=t<N or (t and rep[t]==d):
        raise ValueError(('Invalid signed literal',d,t))
    return tuple(sorted({d,rep[add(d,t)],rep[sub(d,t)]}))
def family(d,t):
    return axes(d,t)[0],t

def blocks(mask,d,t):
    i=d*N+t
    return (mask[i>>3]>>(i&7))&1

def closure(seed,known,limit=28):
    points=list(seed)
    present=set(points)
    assert len(present)==len(points)
    trace=[]
    for i,x in enumerate(points):
        for j in range(i):
            y=points[j];d=rep[sub(x,y)]
            t=known.get(d)
            if t is None:continue
            z=sub(sub(t,x),y)
            if z in present:continue
            assert z!=x and z!=y
            present.add(z);points.append(z);trace.append([x,y,d,t,z])
            if len(points)>=limit:return points,trace
    return points,trace

def extend(bare,selected):
    known=dict(bare)
    for d,t in selected:
        for a in axes(d,t):
            if known.setdefault(a,t)!=t:return None
    return known

class Prior:
    def __init__(self,bare,mask,rules):
        self.bare=bare;self.mask=mask;self.imp=defaultdict(set);self.clauses=defaultdict(list)
        count=0
        for line in rules.splitlines():
            kind,*data=line.split();row=list(map(int,data))
            if kind=='I':
                self.imp[row[0]].add(divmod(row[1],N))
            elif kind=='C':
                n,*cells=row;assert len(cells)==n
                self.clauses[cells[0]].append(frozenset(cells));count+=1
            else:raise ValueError(kind)
        assert count==8453

    def conflict(self,families):
        # Logical implication, functional clash, forbidden cell, or a short collinear triple.
        pending=list(families)+list(self.bare.items())
        fixed={};cells=set()
        while pending:
            d,t=pending.pop()
            for a in axes(d,t):
                if a in fixed:
                    if fixed[a]!=t:return True
                    continue
                if blocks(self.mask,a,t):return True
                fixed[a]=t;cell=a*N+t;cells.add(cell);pending.extend(self.imp.get(cell,()))
        if any(c<=cells for a in cells for c in self.clauses.get(a,())):return True
        shorts=sorted(a for a,b in fixed.items() if b==0)
        for i,a in enumerate(shorts):
            for b in shorts[:i]:
                if fixed.get(rep[add(a,b)])==0 or fixed.get(rep[sub(a,b)])==0:return True
        return False

def mine(args):
    bare=dict(tuple(map(int,s.split())) for s in (args.data/'initial.txt').read_text().splitlines())
    assert len(bare)==109
    fragments=[]
    for s in (args.data/'fragments.txt').read_text().splitlines():
        idx,n,*F=map(int,s.split());assert idx==len(fragments) and n==len(F)
        fragments.append(tuple(F))
    assert len(fragments)==3481
    mask=args.mask.read_bytes();assert len(mask)==597872
    prior=Prior(bare,mask,args.rules.read_text())
    assert not prior.conflict([])
    @lru_cache(None)
    def seed_of(fid):
        F=fragments[fid];target=set(F)
        for tri in itertools.combinations(F,3):
            closed,trace=closure(tri,bare)
            if target<=set(closed):return tri
        return None
    dossier=args.case_data
    primary=json.loads((dossier/'fixed-host-quotient.json').read_bytes())['primary_tables']
    case_tables={k:json.loads((dossier/('primary-'+str(k)+'-native-35.json')).read_bytes())['cases'] for k in (1660,1664)}
    counter=defaultdict(int);found={};tested=set()
    if args.output.exists():
        for s in args.output.read_text().splitlines():
            r=json.loads(s);found[frozenset(map(tuple,r['extra_signed_families']))]=r
    with args.output.open('a',buffering=1) as out:
        for line in args.records.read_text().splitlines():
            leaf=json.loads(line);fid=leaf['fragment']
            source=leaf['trace'];counter['capacity_leaf_records']+=1
            for x,y,d,t,z in source:
                assert x!=y and rep[sub(x,y)]==d and sub(sub(t,x),y)==z
            new=tuple(sorted({family(d,t) for x,y,d,t,z in source if bare.get(d)!=t}))
            path=leaf['file']
            if '/hosted-native-1660-72/records/' in path:
                k=1660;i=int(path.split('/records/',1)[1].split('/')[0])
            else:
                folder=path.split('/after-153/',1)[1].split('/')[0]
                if '-' not in folder:continue
                k,i=map(int,folder.split('-'))
            if k not in case_tables or not (0<=i<len(case_tables[k])):continue
            fixed=tuple(sorted({family(d,t) for d,t in primary[0 if k==1660 else 1]+case_tables[k][i]['cells'] if bare.get(d)!=t}))
            key=fid,new,fixed
            if key in tested:continue
            tested.add(key)
            seed=seed_of(fid)
            if seed is None:continue
            def evidence(S):
                known=extend(bare,S)
                if known is None:return []
                points,trace=closure(seed,known)
                return (points,trace) if len(points)>=28 else []
            if not evidence(new):
                pool=tuple(sorted(set(new)|set(fixed)))
                if not evidence(pool):continue
                reduced=set(pool)
                for value in fixed+new:
                    if value in reduced and evidence(reduced-{value}):reduced.remove(value)
                new=tuple(sorted(reduced))
            if not evidence(new):continue
            counter['reconstructed_conditional_closure']+=1
            choices=set()
            if len(new)<=9:
                for n in range(1,len(new)+1):
                    for seq in itertools.combinations(new,n):
                        smallset=frozenset(seq)
                        if any(a<=smallset for a in choices):continue
                        if evidence(seq):choices.add(smallset)
            else:
                for order in [new,tuple(reversed(new)),new[::2]+new[1::2]]:
                    active=set(new)
                    for f in order:
                        if evidence(active-{f}):active.remove(f)
                    choices.add(frozenset(active))
            for chosen in sorted(choices,key=lambda q:(len(q),sorted(q))):
                if any(a<=chosen for a in found) or prior.conflict(chosen):continue
                if not all(not evidence(chosen-{x}) for x in chosen):raise ValueError('Nonminimal against this seed')
                points,trace=evidence(chosen)
                r={'source_blob':leaf['blob'],'source_file':leaf['file'],'source_fragment':fid,'initial_triple':seed,'extra_signed_families':sorted(chosen),
                   'original_signed_cells_used':sorted({(d,t) for x,y,d,t,z in trace if bare.get(d)==t}),'points':points,'trace':trace}
                found[chosen]=r
                print(json.dumps(r,separators=(',',':')),file=out,flush=True)
                counter['published_in_this_pass']+=1
    print(json.dumps({'counts':dict(counter),'unique_fragment_literal_sets':len(tested),'novel_total':len(found),
       'source_mask_sha256':hashlib.sha256(mask).hexdigest(),'source_rules_sha256':hashlib.sha256(args.rules.read_bytes()).hexdigest()},sort_keys=True))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for param in ['data','mask','rules','records','output','case_data']:parser.add_argument(param,type=Path)
    mine(parser.parse_args())
