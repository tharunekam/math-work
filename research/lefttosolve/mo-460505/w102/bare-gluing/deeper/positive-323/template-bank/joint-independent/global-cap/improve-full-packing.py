"""Repair a complete native-support packing with target-directed signed host substitutions."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import random
import runpy


def main(a):
    load=lambda p:json.loads(Path(p).read_bytes())
    search=runpy.run_path(str(a.search))
    _,spec,labels,opts,index,rules,*_=search['signed_input'](a)
    names=spec['names'];rest=spec['restline'];rng=random.Random(a.seed)
    base=load(a.start)['best'];assert base['placed']==36
    current={r['orbit']:r['signed_id'] for r in base['selected']}
    def option(i,sid):
        r=opts[i][index[i][sid]];sig=next(b for s,b in r[5] if s==sid)
        return r,sig
    def state(ids):
        N=spec['base_ns'];S=1<<spec['idx']((0,0,0,0,0,0,1));facts=0
        for i,sid in ids.items():
            row,sig=option(i,sid)
            assert not row[0]&(N|S) and not row[1]&N
            N|=row[0];S|=row[1];facts|=sig
        assert not any(facts&r==r for r in rules)
        counts=Counter()
        for u,v in combinations(names(S),2):
            for z in names(rest(u,v)):counts[z]+=1
        c=sum(counts[u] for u in names(S))//3
        return N,S,facts,counts,c
    def replacements(i,ids):
        N,S,facts,cover,score=state({k:v for k,v in ids.items()if k!=i});poss=[]
        for row in opts[i]:
            if row[0]&(N|S) or row[1]&N:continue
            T=row[1];new=list(names(T&~S))
            if (T|S).bit_count()>112:continue
            increment=sum(cover[p]for p in new)+sum((rest(x,y)&S).bit_count() for x,y in combinations(new,2))
            for sid,signature in row[5]:
                total=signature|facts
                if any(total&mask==mask for mask in rules):continue
                poss.append((score+increment,(T|S).bit_count(),sid))
        return poss
    def publish():
        N,S,facts,counts,actual=state(best_ids);assert actual==best_rank[0]
        collinear={tuple(sorted((labels[x],labels[y],labels[z]))) for x,y in combinations(names(S),2) for z in names(rest(x,y)&S)}
        assert len(collinear)==actual
        selected=[];spaces=[]
        for i,sid in sorted(best_ids.items()):
            row,sig=option(i,sid);ns,T,fs,v,a0,variants=row;sa,sv=divmod((sid-1)%4,2)
            H=ns|T|spec['Gs'][i];assert all((H&K).bit_count()<=1 for K in spaces);spaces.append(H)
            selected.append({'orbit':i,'signed_id':sid,'v':labels[v],'a':labels[a0],'sign_a':sa,'sign_v':sv})
        best={'placed':len(selected),'selected':selected,'short_directions':sorted(labels[x]for x in names(S)),
              'distinct_short_directions':S.bit_count(),'all_collinear_short_triples':sorted(collinear),'collinear_short_triple_count':actual,
              'pairwise_vector_plane_intersections_at_most_one_projective_point':True,'shared_nonshort_direction_count':0,'asserts_geometric_extension':False}
        result={'sample':323,'base_sha256':sha256(a.start.read_bytes()).hexdigest(),'seed':a.seed,
                'completed_sweeps':iteration+1,'accepted_global_best':trace,'best':best,'ambient_completion_proved':False}
        tmp=a.output.with_suffix('.tmp');tmp.write_text(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n');tmp.replace(a.output)
    best_ids=dict(current);N,S,facts,counts,c=state(current);best_rank=(c,S.bit_count());trace=[];stall=0
    for iteration in range(a.sweeps):
        changes=[];factors=list(range(36));rng.shuffle(factors)
        for i in factors:
            rows=replacements(i,current)
            # Signs coincide geometrically. A different sign can preserve
            # viability for subsequent portable signed-defect conjunctions.
            noncurrent=[(n,t,s) for n,t,s in rows if (s-1)//4!=(current[i]-1)//4]
            if not noncurrent:continue
            n,t,s=min(noncurrent,key=lambda item:(item[0],item[1],rng.random()))
            changes.append((n,t,rng.random(),i,s))
        if not changes:break
        cur_rank=state(current);rank=(cur_rank[4],cur_rank[1].bit_count())
        improving=[r for r in changes if r[:2]<rank]
        if improving:
            chosen=min(improving);stall=0
        else:
            stall+=1
            if stall%5==4:
                current=dict(best_ids);continue
            chosen=rng.choice(sorted(changes)[:rng.randint(2,10)])
        n,t,_,i,s=chosen;current[i]=s
        if (n,t)<best_rank:
            best_rank=n,t;best_ids=dict(current);trace.append([iteration,n,t]);publish()
            print('Full 36-host repair',iteration,'collinear triples',n,'shorts',t,flush=True)
        if not n:break
    publish()


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('canonical','algebra','crosswalk','shortdomain','clauses','expanded','search','start','output'):
        p.add_argument('--'+n,type=Path,required=True)
    p.add_argument('--seed',type=int,required=True);p.add_argument('--sweeps',type=int,default=25)
    p.set_defaults(physical=False,latest_masks=True);main(p.parse_args())
