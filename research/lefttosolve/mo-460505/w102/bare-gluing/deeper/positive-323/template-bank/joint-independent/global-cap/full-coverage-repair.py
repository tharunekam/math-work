"""Seek signed coverage of all 36 original supports while minimizing short-cap violations."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import random
import runpy


def packed(x):
    return json.dumps(x,sort_keys=True,separators=(',',':')).encode()


def main(a):
    core=runpy.run_path(str(a.search))
    driver,spec,labels,opts,by_id,rules,_,base,excluded=core['signed_input'](a)
    names=spec['names'];rest=spec['restline'];rng=random.Random(a.seed)
    zero=(spec['base_ns'],1<<spec['idx']((0,0,0,0,0,0,1)),0)
    def step(state,i,j,sig):
        N,S,signature=state;extra,T,*_=opts[i][j]
        assert extra&(N|S)==0 and T&N==0
        return N|extra,S|T,signature|sig
    def profile(S):
        cnt=Counter()
        for u,v in combinations(names(S),2):
            for z in names(rest(u,v)):cnt[z]+=1
        return cnt
    def increment(S,T,cnt):
        fresh=list(names(T&~S))
        return sum(cnt[y] for y in fresh)+sum((rest(u,v)&S).bit_count() for u,v in combinations(fresh,2))
    def persist():
        result={'sample':323,'trials_finished':trial+1,'seed':a.seed,'geometry_count':sum(map(len,opts)),
                'existing_signed_clause_count':len(rules),'best':best_row,
                'full_ambient_steiner_structure_proved':False}
        temp=a.output.with_suffix('.tmp');temp.write_bytes(packed(result)+b'\n');temp.replace(a.output)
    best_rank=(-1,-10**6,-10**6);best_row=None;elite=[]
    for trial in range(a.trials):
        state=zero;chosen=[];cnum=0
        if elite and trial%7:
            reference=rng.choice(elite)[2]
            if len(reference)>5:
                kept=rng.sample(reference,rng.randint(max(0,len(reference)-13),len(reference)-3))
                for i,j,sid,sig in kept:
                    state=step(state,i,j,sig);chosen.append((i,j,sid,sig))
        N,S,facts=state;counts=profile(S);cnum=sum(counts[x] for x in names(S))//3
        remaining=set(range(36))-{i for i,j,s,t in chosen}
        while remaining:
            N,S,facts=state
            live={i:[j for j,r in enumerate(opts[i]) if not(r[0]&(N|S) or r[1]&N)] for i in remaining}
            nonempty=[i for i in live if live[i]]
            if not nonempty:break
            i=min(nonempty,key=lambda k:len(live[k])*rng.uniform(.7,1.5))
            remaining.remove(i);candidates=live[i];rng.shuffle(candidates)
            ranked=[]
            for j in candidates:
                r=opts[i][j];T=r[1]
                # Fixed cap points cannot disappear in a completion.
                if (S|T).bit_count()>112:continue
                variants=[(sid,sig) for sid,sig in r[5] if not any((sig|facts)&m==m for m in rules)]
                if not variants:continue
                add=increment(S,T,counts);new=(T&~S).bit_count()
                sid,sig=rng.choice(variants)
                score=add+1.8*new+rng.uniform(0,2.8)
                ranked.append((score,j,add,sid,sig))
            if not ranked:continue
            score,j,add,sid,sig=min(ranked)
            T=opts[i][j][1]
            for u in names(T&~S):
                for v in names(S):
                    for z in names(rest(u,v)):counts[z]+=1
                S|=1<<u
            cnum+=add
            state=step(state,i,j,sig);chosen.append((i,j,sid,sig))
        N,S,facts=state
        exact=sum(counts[x] for x in names(S))//3
        assert exact==cnum
        rank=(len(chosen),-cnum,-S.bit_count())
        elite.append((rank,rng.random(),chosen));elite.sort(reverse=True);elite=elite[:7]
        if rank>best_rank:
            rows=[];planes=[]
            for i,j,sid,sig in chosen:
                ns,T,fs,v,a0,variants=opts[i][j];H=ns|T|spec['Gs'][i]
                assert all((H&K).bit_count()<=1 for K in planes)
                planes.append(H);sa,sv=divmod((sid-1)%4,2)
                rows.append({'orbit':i,'signed_id':sid,'v':labels[v],'a':labels[a0],'sign_a':sa,'sign_v':sv})
            collinear={tuple(sorted((labels[u],labels[v],labels[z]))) for u,v in combinations(names(S),2) for z in names(rest(u,v)&S)}
            assert len(collinear)==cnum
            best_rank=rank;best_row={'placed':len(rows),'selected':rows,'short_directions':sorted(labels[x]for x in names(S)),
                                      'distinct_short_directions':S.bit_count(),'all_collinear_short_triples':sorted(collinear),
                                      'collinear_short_triple_count':cnum,'shared_nonshort_direction_count':0,
                                      'pairwise_vector_plane_intersections_at_most_one_projective_point':True,
                                      'asserts_geometric_extension':False}
            persist();print(trial,'covered',len(chosen),'collinear short triples',cnum,'distinct shorts',S.bit_count(),flush=True)
        if trial%10==9:persist()
        if rank[0]==36 and cnum==0:break
    persist()


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('canonical','algebra','crosswalk','shortdomain','clauses','expanded','search','output'):
        p.add_argument('--'+n,type=Path,required=True)
    p.add_argument('--seed',type=int,required=True);p.add_argument('--trials',type=int,default=24)
    p.set_defaults(physical=False,latest_masks=True)
    main(p.parse_args())
