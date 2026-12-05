"""Stratified simultaneous continuation from a mixed prefix using its mandatory nonvector fragments."""
import argparse
from collections import defaultdict,Counter
import ctypes
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import random
import runpy
import tempfile


def read(path):return json.loads(path.read_bytes())
def pack(x):return json.dumps(x,sort_keys=True,separators=(',',':')).encode()


def main(a):
    g=runpy.run_path(str(a.algebra));add,sub,pg,neg=g['add'],g['sub'],g['pg'],g['NEG'];need=g['require']
    full=runpy.run_path(str(a.domains))
    driver,spec,labels,options,index,rules,tables,base,excluded=full['signed_input'](a)
    old=g['bare'](a.canonical)[1];rng=random.Random(a.seed)
    norm=lambda x,y:tuple(sorted((x,y)))
    coords=[[d//(3**i)%3 for i in range(7)] for d in range(2187)]
    shapes=read(a.obstructions)['rows']
    previously={tuple(sorted((h['orbit'],h['signed_id']) for h in s['hosts'])) for s in shapes}
    @lru_cache(maxsize=65536)
    def projective_line(x,y):
        if x==y:return (x,)
        return tuple(sorted((x,y,pg(add(x,y)),pg(sub(x,y)))))
    def rank_above_three(F):
        pivots=[];basis=[]
        for x in F[1:]:
            row=coords[sub(x,F[0])][:]
            for i,b in zip(pivots,basis):
                if row[i]:
                    c=row[i];row=[(z-c*v)%3 for z,v in zip(row,b)]
            if not any(row):continue
            i=next(i for i,c in enumerate(row)if c)
            if row[i]==2:row=[2*c%3 for c in row]
            pivots.append(i);basis.append(row)
            if len(pivots)==4:return True
        return False
    chosen=read(a.input)[a.root];D=dict(base);used=spec['base_ns'];S=1<<spec['idx']((0,0,0,0,0,0,1));built=[];signature=0
    for h in chosen:
        i=h['orbit'];sid=h['signed_id']
        need(sid in index[i],'A fresh proof excludes this prefix')
        ns,T,fs,v,a0,variants=options[i][index[i][sid]]
        need(all_pg:=set(labels[z]for z in spec['names'](spec['Gs'][i]|ns|T)),'Missing host')
        built.append(all_pg);signature|=next(f for case,f in variants if case==sid)
        used|=ns;S|=T
        for d,s in tables[i,sid].items():D[d]=D[neg[d]]=s
    need(not any(signature&r==r for r in rules),'A sparse theorem excludes this root')
    signed=sorted(D);nonshort={labels[z] for z in spec['names'](excluded|used)}
    fragments=[];seen=set();seed_count=0
    for u,v in combinations(signed,2):
        if min((u,v),norm(neg[u],sub(v,u)),norm(neg[v],sub(u,v)))!=(u,v):continue
        if not g['noncollinear'](D,[0,u,v]):continue
        seed_count+=1;points,_=g['generated'](D,[0,u,v],28)
        need(len(points)<28,'Root has direct oversized triangle')
        if len(points)<5:continue
        F=tuple(sorted(points))
        if F in seen or not rank_above_three(F):continue
        seen.add(F);fragments.append(([0,u,v],F))
    need(len(fragments)>1000,'Unexpectedly few mandatory nonvector fragments')
    requirements=defaultdict(set);banned=set();witness={};tuplecount=0
    for j,(seed,F) in enumerate(fragments):
        outside={}
        for x,y in combinations(F,2):
            z=sub(x,y);d=pg(z);s=D.get(z)
            if d in nonshort:outside.setdefault(neg[add(x,y)],(x,y,'nonshort midpoint'))
            if s:
                w=sub(s,add(x,y));need(w in F,'Direct fragment is not line-closed on this known pair')
                W=g['span'](z,s)
                for n in W:
                    q=add(x,n)
                    if q not in (x,y,w):outside.setdefault(q,(x,y,'forced vector support'))
        need(set(F).isdisjoint(outside),'Bare rooted nonvector-plane inconsistency')
        for x,y in combinations(F,2):
            d=pg(sub(x,y))
            if d in D:continue
            m=add(x,y)
            for w in outside:
                s=add(m,w)
                if s in (d,neg[d]):continue
                arms={d,pg(add(d,s)),pg(sub(d,s))}
                for k in arms:banned.add((k,s))
        for x,y,z in combinations(F,3):
            d=pg(sub(x,y));e=pg(sub(x,z));f=pg(sub(y,z));s=add(x,add(y,z));L=projective_line(d,e)
            for u in (d,e,f):requirements[L].add((u,s))
            tuplecount+=1
    @lru_cache(maxsize=2048)
    def local_requirements(H):
        groups={(x,)for x in H}
        groups.update(projective_line(x,y)for x,y in combinations(H,2))
        return set().union(*(requirements[k]for k in groups))
    candidates={};counts=[]
    shortlist_by_geometry={}
    for i,group in enumerate(options):
        if any(h['orbit']==i for h in chosen):continue
        accepted=[];reasons=Counter()
        for ns,T,fs,vi,ai,variants in group:
            H=spec['Gs'][i]|ns|T
            if ns&(used|S) or T&used or fs&S or any(spec['restline'](u,v)&T for u,v in combinations(spec['names'](S),2)):
                continue
            localH=tuple(labels[z] for z in spec['names'](H))
            required=local_requirements(localH)
            for sid,facts in variants:
                tab=tables[i,sid]
                if any((signature|facts)&r==r for r in rules):
                    reasons['sparse']+=1;continue
                total={**D,**tab}
                if any(total.get(d)!=s for d,s in required):
                    reasons['conditional positive']+=1;continue
                if any((d,s) in banned for d,s in tab.items()):
                    reasons['conditional negative']+=1;continue
                key=tuple(sorted([(h['orbit'],h['signed_id']) for h in chosen]+[(i,sid)]))
                if key in previously:reasons['previously screened fourth host']+=1;continue
                sa,sv=divmod((sid-1)%4,2);row={'orbit':i,'signed_id':sid,'v':labels[vi],'a':labels[ai],'sign_a':sa,'sign_v':sv}
                accepted.append(row)
        rng.shuffle(accepted);candidates[i]=accepted[:a.per_orbit]
        counts.append({'orbit':i,'fresh_individually_compatible_signs':len(accepted),'reasons':dict(reasons)})
    pairs=[k for v in candidates.values() for k in v];rng.shuffle(pairs)
    out={'sample':323,'root':chosen,'six_table_and_external_negative_cells':394514,'portable_clauses_used':len(rules),
         'root_seeds_checked':seed_count,'distinct_normalized_nonvector_fragments':len(fragments),'fragment_triples':tuplecount,
         'conditional_positive_span_arm_sum_count':sum(map(len,requirements.values())),'conditional_negative_arm_sum_count':len(banned),
         'other_supports':counts,'per_orbit_sample_limit':a.per_orbit,'sample_seed':a.seed,'fourth_cases':[],'ambient_completion_proved':False}
    def save():
        target=a.output.with_suffix('.tmp');target.write_bytes(pack(out)+b'\n');target.replace(a.output)
    save()
    dll=ctypes.CDLL(str(a.checker.resolve()));arr=ctypes.c_short*2187
    need(sha256(a.checker.read_bytes()).hexdigest()=='9fbfb6803f5eccec9aedb331b36b5b53115e0ca432a5ed960a492ec2bf4a3862','Unexpected checker')
    for j,row in enumerate(pairs):
        new=dict(D)
        for d,s in tables[row['orbit'],row['signed_id']].items():new[d]=new[neg[d]]=s
        stage,code,w=driver['check'](dll,arr(*(new.get(k,-1)for k in range(2187))))
        result={'host':row,'stage':stage,'code':code,'detail':w}
        if not code:
            result['defects']=sorted(new.items())
        out['fourth_cases'].append(result)
        if not code or j%16==15:save()
    save();print('Root',a.root,'fragments',len(fragments),'fresh signed choices',sum(r['fresh_individually_compatible_signs']for r in counts),
                 'sampled',len(pairs),'canonical survivors',sum(not r['code']for r in out['fourth_cases']),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('canonical','algebra','domains','crosswalk','shortdomain','clauses','expanded','input','obstructions','checker','output'):
        p.add_argument('--'+n,type=Path,required=True)
    p.add_argument('--root',type=int,required=True);p.add_argument('--per-orbit',type=int,default=2);p.add_argument('--seed',type=int,required=True)
    p.set_defaults(physical=True,latest_masks=True);main(p.parse_args())
