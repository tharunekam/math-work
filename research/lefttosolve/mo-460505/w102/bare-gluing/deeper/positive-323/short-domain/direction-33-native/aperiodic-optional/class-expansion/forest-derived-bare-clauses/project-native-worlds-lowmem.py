#!/usr/bin/env python3
"""Reconstruct the disjoint native projections with compact integer row and clause encodings."""
import argparse
import collections
import hashlib
import itertools
import json
import zlib
import base64
from pathlib import Path
from array import array

N=2187
def tiny(x,y):
    return (x%3+y%3)%3+3*tiny(x//3,y//3) if x or y else 0
lo=[[tiny(a,b) for b in range(81)] for a in range(81)]
hi=[[81*tiny(a,b) for b in range(27)] for a in range(27)]
def add(a,b):return lo[a%81][b%81]+hi[a//81][b//81]
opp=[add(d,d) for d in range(N)];rep=[min(d,opp[d]) for d in range(N)]
def arms(d,t):return (d,rep[add(d,t)],rep[add(d,opp[t])]) if t else (d,)
def code(d,t):return min(arms(d,t))*N+t
def read(p):return json.loads(p.read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
def put(raw,d,t):
    c=d*N+t;raw[c//8]|=1<<(c%8)
def has(raw,d,t):
    c=d*N+t;return (raw[c//8]>>(c%8))&1

def run(args):
    study=args.study;dossier=study.parent.parent;k=args.primary
    spec=read(dossier/'fixed-host-quotient.json');cat=spec['catalogue'];bare={(1,0)};marks=[]
    for trip in cat['specification']:
        labels=[]
        for n,r in enumerate(trip):
            x=0
            for v in cat['rows'][r]:x=3*x+v
            labels.append(3*x+(cat['phases'][r]+(n==2))%3)
        t=add(labels[0],add(labels[1],labels[2]));axes={rep[add(x,opp[y])] for x,y in itertools.combinations(labels,2)}
        assert len(axes)==3
        bare.update((d,t) for d in axes);marks.append(axes|{rep[t]})
    assert len(bare)==109
    clauses=read(args.clauses)['records'];named={}
    local=[]
    for row in clauses:
        a=0
        for d,t in row['extra_signed_families']:
            c=code(d,t);i=named.setdefault(c,len(named));a|=1<<i
        local.append(a)
    g=collections.defaultdict(set)
    rules=args.rules.read_bytes()
    for raw in rules.decode().splitlines():
        if raw.startswith('I '):
            _,x,y=raw.split();g[code(*divmod(int(x),N))].add(code(*divmod(int(y),N)))
    cache={}
    def close_literal(c):
        if c not in named and c not in g:return 0
        if c in cache:return cache[c]
        seen={c};stack=[c];v=0
        while stack:
            x=stack.pop()
            if x in named:v|=1<<named[x]
            for y in g.get(x,()):
                if y not in seen:seen.add(y);stack.append(y)
        cache[c]=v;return v
    def flags(pairs):
        b=0
        for d,t in pairs:b|=close_literal(code(d,t))
        return b
    root=flags(list(bare)+spec['primary_tables'][0 if k==1660 else 1]);cases=read(dossier/('primary-'+str(k)+'-native-35.json'))['cases']
    allrows=[{} for _ in range(36)];bits=[{} for _ in range(36)]
    for line in args.bank.read_text().splitlines():
        s,i,*data=map(int,line.split());pairs=list(zip(data[::2],data[1::2]));assert len(pairs)==13
        allrows[s][i]=array('I',(d*N+t for d,t in pairs));bits[s][i]=flags(pairs)
    baseline={r['original']:r for r in read(study/'after-153'/('secondary-disjunction-'+str(k)+'-190.json'))['sources']}
    partition=read(args.partition)
    worlds=[];failed=[];before=[set() for _ in range(36)];after=[set() for _ in range(36)]
    universal=(1<<len(named))-1
    for index,native,*_ in next(a['unclassified'] for a in partition['primary_models'] if a['primary']==k):
        f=baseline[index];assert f['native']==native
        if f.get('root_path'):
            b=(study/f['root_path']).read_bytes();assert sha(b)==f['root_sha256']
            opts=read(study/f['root_path'])['receipt']['remaining_all_options']
            domain=[set(ids)&bits[s].keys() for s,ids in enumerate(opts)]
        else:
            domain=[set(c) for c in allrows];domain[19]={native}
        start=list(map(len,domain));assert all(domain)
        for s,rows in enumerate(domain):before[s].update(rows)
        known=root|flags(cases[index]['cells']);rounds=[]
        while True:
            todo={q&~known for q in local};todo=tuple(sorted(todo,key=int.bit_count))
            safe={0:True};shortened=[]
            for s,ids in enumerate(domain):
                remaining=set()
                for i in ids:
                    v=bits[s][i]
                    if v not in safe:safe[v]=not any(v&q==q for q in todo)
                    if safe[v]:remaining.add(i)
                shortened.append(remaining)
            counts=list(map(len,shortened))
            if 0 in todo or not all(shortened):
                failed.append({'index':index,'id':native,'empty':next((s for s in range(36) if not shortened[s]),-1),'rounds':rounds,'known':format(known,'x'),'counts':counts});break
            new=known
            for s,ids in enumerate(shortened):
                each=universal
                for i in ids:
                    each&=bits[s][i]
                    if each==0:break
                new|=each
            if new==known:
                for s,ids in enumerate(shortened):after[s].update(ids)
                worlds.append({'index':index,'id':native,'source':f.get('root_path'),'original_counts':start,'rounds':rounds,'counts':counts});break
            rounds.append({'new_mask':format(new^known,'x'),'counts':counts});known=new;domain=shortened
    possible=[{v for i in ids for v in allrows[s][i]} for s,ids in enumerate(after)]
    prior=args.prior.read_bytes();updated=bytearray(prior);native_bits=bytearray(len(prior));changes=[]
    for x in set.union(*possible):native_bits[x//8]|=1<<(x%8)
    for s,mark in enumerate(marks):
        lines=set()
        for u in mark:
            for v in range(1,N):
                if rep[v]!=v or v==u:continue
                lines.add(tuple(sorted([u,v,rep[add(u,v)],rep[add(u,opp[v])]])))
        for L in sorted(lines):
            for h in L:
                a=[x for x in L if x!=h]
                for t in [h,opp[h]]:
                    n=sum(1-has(updated,d,t) for d in a)
                    if n and all(d*N+t not in possible[s] for d in a):
                        changes.append([a[0],t,s,n])
                        for d in a:put(updated,d,t)
    lost=[sorted(b-e) for b,e in zip(before,after)]
    focus=[[13,169],[13,170],[13,1538],[13,2905],[13,2906],[24,673],[24,674]]
    out={'specimen':323,'condition':[1297,33],'primary':k,'partition_sha256':sha(args.partition.read_bytes()),'clauses_sha256':sha(args.clauses.read_bytes()),
      'absolute_and_previous_sha256':sha(prior),'rules_sha256':sha(rules),'named_families':[divmod(c,N) for c in named],'source_clause_count':len(local),'worlds':worlds,'failed':failed,
      'native_options_before':list(map(len,before)),'native_options_after':list(map(len,after)),'newly_removed_by_support':lost,
      'requested_native_crosswalk':[[s,i,i in allrows[s],i in before[s],i in after[s]] for s,i in focus],
      'native_possible_cells':sum(v.bit_count() for v in native_bits),'native_possible_sha256':sha(native_bits),'native_possible_zlib_base64':base64.b64encode(zlib.compress(native_bits,9)).decode(),
      'added_cells':sum(c.bit_count()-b.bit_count() for c,b in zip(updated,prior)),'signed_representatives_with_native_witness':changes,'updated_sha256':sha(updated),
      'updated_cells':sum(v.bit_count() for v in updated)}
    assert out['added_cells']==sum(r[3] for r in changes)
    args.output.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(json.dumps({f:out[f] for f in ('primary','added_cells','native_possible_cells','updated_sha256','requested_native_crosswalk')}))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('primary',type=int,choices=[1660,1664])
    for n in ('study','bank','partition','clauses','prior','rules','output'):p.add_argument(n,type=Path)
    run(p.parse_args())
