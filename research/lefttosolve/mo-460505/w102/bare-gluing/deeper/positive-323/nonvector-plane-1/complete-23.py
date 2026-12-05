"""Exhaust the four remaining points using point implications and exact translation-intersection sizes."""
import argparse
from collections import Counter,defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys


def need(ok,msg):
    if not ok:raise ValueError(msg)


def read(p):return json.loads(p.read_bytes())


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('geometry','root','intervals','output'):parser.add_argument('--'+key,type=Path,required=True)
    a=parser.parse_args();sys.path.insert(0,str(a.geometry.resolve()))
    from verify_wide import add,sub,neg,rep
    base=read(a.root);P=tuple(sorted(base['protected_plane_points']))
    need(len(P)==23 and base['additional_point']==231 and 238 in P,'Not the declared 23-point branch')
    cases={}
    for f in sorted(a.intervals.glob('points-*.json')):
        for r in read(f)['cases']:
            need(r['point']not in cases,'Duplicate third trial');cases[r['point']]=r
    need(len(cases)==592 and set(cases)==set(range(2187))-set(P)-set(base['excluded_points']),'Incomplete third-point universe')
    live={k:r for k,r in cases.items()if r['status']=='UNRESOLVED'};initial_live=len(live)
    while True:
        bad=[k for k,r in live.items()if set(r['points'])-set(P)-set(live)]
        if not bad:break
        for k in bad:del live[k]
    labels=sorted(live);index={q:i for i,q in enumerate(labels)};n=len(labels);Pset=set(P)
    required=[]
    for q in labels:required.append(sum(1<<index[u] for u in set(live[q]['points'])-Pset))
    def takebits(mask):
        while mask:
            bit=mask&-mask;yield bit.bit_length()-1;mask-=bit
    for i,mask in enumerate(required):need((mask>>i)&1,'A trial misses its own point')
    while True:
        nxt=[]
        for row in required:
            v=row
            for i in takebits(row):v|=required[i]
            nxt.append(v)
        if nxt==required:break
        required=nxt
    U=sorted([*P,*labels]);orig=set(P);fixed_diff=Counter()
    bydir=defaultdict(list);pairdir={}
    for x,y in combinations(U,2):
        d=rep(sub(x,y));pairdir[x,y]=d
        opt=(0 if x in orig else 1<<index[x])|(0 if y in orig else 1<<index[y])
        if opt:bydir[d].append(opt)
        else:fixed_diff[d]+=1
    need(len(P)==23 and sum(fixed_diff.values())==253,'Wrong starting differences')
    signed_add=lru_cache(30000)(add);negative=lru_cache(2200)(neg)
    visited=set();counts=Counter();done=[];digest=sha256();limit=4
    def close_mask(m):
        for i in takebits(m):
            m|=required[i]
            if m.bit_count()>limit:break
        return m
    def dfs(m):
        if m in visited:return
        visited.add(m);digest.update(m.to_bytes((n+7)//8,'little'))
        more=[labels[i] for i in takebits(m)];pts=sorted([*P,*more]);counter=fixed_diff.copy();now=len(more)
        for q in more:
            for old in P:counter[pairdir[min(q,old),max(q,old)]]+=1
        for x,y in combinations(more,2):counter[pairdir[min(x,y),max(x,y)]]+=1
        violation=[r for r,k in counter.items()if k>=4]
        if len(violation)>1:
            counts['two distinct periods of nonvector plane']+=1;return
        if violation:
            r=violation[0];per={signed_add(q,s)for q in pts for s in (r,negative(r))}
            if not per<=orig|set(labels):
                counts['period demands an excluded point']+=1;return
            needmask=m
            for q in per-orig:needmask|=required[index[q]]
            if needmask.bit_count()>limit:
                counts['period exceeds four remaining positions']+=1;return
            if needmask!=m:
                counts['forced period expansion']+=1;dfs(needmask);return
        unmet=[r for r,k in counter.items()if k==2]
        if now==limit:
            if unmet:counts['27 point set has a two-point translated intersection']+=1;return
            counts['passes every translated self-intersection cardinality']+=1;done.append(more);return
        best=None
        for d in unmet:
            options=set()
            for pair in bydir[d]:
                nx=pair&~m
                if not nx:continue
                mm=m
                for i in takebits(nx):mm|=required[i]
                if mm.bit_count()<=limit:options.add(mm)
            if not options:
                counts['no possible third pair in a repeated direction']+=1;return
            if best is None or len(options)<len(best):best=options
        if best is None:
            best={m|r for r in required if r&~m and (m|r).bit_count()<=limit}
        counts['branched states']+=1
        for v in sorted(best):dfs(v)
    dfs(0)
    out={'sample':323,'plane':1,'inclusions':[238,231],'assumed_points':P,'ambient_order':2187,'plane_size':27,'starting_option_count':initial_live,
         'eligible_points_after_implication_fixpoint':labels,'unique_subsets_reached':len(visited),'visited_subsets_sha256':digest.hexdigest(),
         'branch_outcomes':dict(counts),'completions_passing_all_translation_intersection_sizes':done,'scope_wholly_excluded':not done,
         'input_sha256':sha256(a.root.read_bytes()).hexdigest(),'ambient_completion_proved':False}
    a.output.write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
    print('Exhausted four slots',n,len(visited),dict(counts),'surviving 27-sets',len(done),flush=True)


if __name__=='__main__':main()
