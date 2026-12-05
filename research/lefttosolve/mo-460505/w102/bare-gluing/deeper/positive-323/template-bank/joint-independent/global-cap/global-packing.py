"""Bounded ruin-and-recreate search on the 36 original vector supports of specimen 323."""
import argparse
from base64 import b64decode
from collections import Counter,defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations,product
import json
from pathlib import Path
import random
import runpy
import tempfile
from zlib import decompress


def check(ok,why):
    if not ok:raise ValueError(why)


def read(path):
    return json.loads(path.read_bytes())


def packed(v):
    return json.dumps(v,sort_keys=True,separators=(',',':')).encode()


def signed_input(a):
    driver=runpy.run_path(str(a.canonical/'screen-one-bose-orbit.py'));model=driver['make_base'](323)
    with tempfile.TemporaryDirectory() as tmp:
        f=Path(tmp)/'input.json';f.write_bytes(packed(model));spec,options=driver['options_after'](f,[])
    labels=[sum(v*3**j for j,v in enumerate(reversed(vec))) for vec in spec['PG']]
    lines=[read(a.clauses/'forbidden-conjunctions.json')['clauses'],read(a.clauses/'minimized-deeper-bank.json')['forbidden_conjunctions'],
           read(a.expanded)['forbidden_conjunctions']]
    rules=[tuple(sorted(tuple(f) for f in c['required_extra_projective_defects'])) for group in lines for c in group]
    check(len(set(rules))==len(rules)==56,'Wrong sparse bank')
    facts={f:k for k,f in enumerate(sorted(set(y for x in rules for y in x)))}
    rulem=[sum(1<<facts[f] for f in r)for r in rules]
    masks=read(a.crosswalk)
    negativity=read(a.shortdomain/'bose-forbidden-sums.json')
    ban=decompress(b64decode(negativity['bitmask_zlib_base64']))
    check(sha256(ban).hexdigest()==negativity['bitmask_sha256']=='096a5f411455b16fb8f71653c16e27802d4cc7ce5678ebab6115f5ce190ab4ec',
          'Incorrect extra Bose line exclusions')
    if a.latest_masks:
        parts=[ban]
        for name,wanted in [('pencil','3ec974818437db0dd971295190af245c8946145788d7de2a852f2130faf52b64'),
                            ('symmetric','034d65a5daaf7928c69b019d47304aa23cf932861316e2633508481f31cd765f')]:
            mask=read(a.shortdomain/(name+'-forbidden-sums.json'))
            bits=decompress(b64decode(mask['bitmask_zlib_base64']))
            check(sha256(bits).hexdigest()==wanted,'Incorrect additional line mask')
            parts.append(bits)
        ban=bytes(x|y|z for x,y,z in zip(*parts))
    def banned(d,s):
        pos=d*2187+s;return bool(ban[pos//8] & 1<<(pos%8))
    geo=runpy.run_path(str(a.algebra));neg=geo['NEG']
    base,old=geo['bare'](a.canonical)
    opts=[];by_id=[];physical={}
    for i,choices in options.items():
        row=masks['per_orbit'][i];live=int.from_bytes(decompress(b64decode(row['signed_masks']['survives_all_three'])),'little')
        check(live.bit_count()==row['counts']['survives_all_three'],'Per-orbit input count changed')
        group=[];index={}
        for j,(ns,short,sec,v,a0) in enumerate(sorted(choices,key=lambda t:t[3:])):
            orientation=(live>>(4*j))&15
            if not orientation:continue
            first=spec['line'](spec['holes'][i],a0)&~(1<<a0)
            second=spec['line'](a0,v)&~(1<<v)
            grid=[([labels[z] for z in spec['names'](m)],value) for m,value in [(first,labels[a0]),(second,labels[v]),(short,0)]]
            variants=[]
            for s,(sa,sv) in enumerate(product((0,1),repeat=2)):
                if not orientation>>s&1:continue
                table={};fmask=0;impossible=False
                for block,(directions,value) in enumerate(grid):
                    sign=(sa,sv,0)[block]
                    val=neg[value] if sign else value
                    for d in directions:
                        table[d]=val
                        if banned(d,val):impossible=True
                        if (d,val) in facts:fmask|=1<<facts[(d,val)]
                if impossible or table.get(443)==0 or any(fmask&k==k for k in rulem):continue
                ident=4*j+s+1
                variants.append((ident,fmask))
                if a.physical:physical[i,ident]=table
                index[ident]=len(group)
            if variants:group.append((ns,short,sec,v,a0,tuple(variants)))
        opts.append(group);by_id.append(index)
    nonshort=set(read(a.shortdomain/'direct-census.json')['excluded_short_directions'])|{1446}|set(read(a.shortdomain/'translated-census.json')['additional_forbidden_shorts'])
    nonshort.update(r['direction'] for r in read(a.shortdomain/'merged-unary-obstructions.json')['records'])
    check(read(a.shortdomain/'pencil-short-443.json')['direction_assumed_short']==443,'Unexpected additional pencil proof')
    nonshort.add(443)
    if a.latest_masks:nonshort.update((326,1058))
    nonshort.update((geo['pg'](d)for d,s in base.items() if s))
    bit_for={l:1<<i for i,l in enumerate(labels)}
    excluded=sum(bit_for[x] for x in nonshort)
    return driver,spec,labels,opts,by_id,rulem,physical,base,excluded


def search(a):
    rng=random.Random(a.seed)
    driver,spec,labels,opts,by_id,rules,physical,base,excluded=signed_input(a)
    names=spec['names'];rest=spec['restline']
    full=(1<<len(labels))-1;cap_target=112
    initial_short=1<<spec['idx']((0,0,0,0,0,0,1))
    empty=(spec['base_ns'],initial_short,0,0)
    row_archive=[];elite=[];metric=(-1,-1);unique=set();best=None
    @lru_cache(maxsize=80000)
    def cross(S,d):
        result=0
        for x in names(S):result|=rest(x,d)
        return result
    @lru_cache(maxsize=16000)
    def remaining_upper(S,free):
        # Partition candidate points into cliques of the graph in which an
        # edge means that two additions are collinear with an existing short.
        # This cheap cover stops as soon as at least 112 would remain.
        count=S.bit_count()
        if count+free.bit_count()>a.clique_threshold:return count+free.bit_count()
        left=free
        while left and count<cap_target:
            low=left & -left
            left-=low
            possible=cross(S,low.bit_length()-1)&left
            while possible:
                y=possible&-possible
                left-=y
                possible=(possible-y)&left&cross(S,y.bit_length()-1)
            count+=1
        return count+left.bit_count()

    def enter(state,r,signature):
        ns,S,F,facts=state;new_ns,T,fs,v,a0,variants=r
        if new_ns&(ns|S) or T&(ns|F) or fs&S:return None
        total=facts|signature
        if total!=facts and any(total&k==k for k in rules):return None
        f=F|fs
        for t in names(T&~S):f|=cross(S,t)
        newshort=S|T;new_used=ns|new_ns
        # A future 112-cap cannot use any known nonshort direction or a
        # remaining point on an already determined short secant.
        available=full&~(f|new_used|excluded)
        if (available|newshort).bit_count()<cap_target:return None
        if a.clique_threshold and remaining_upper(newshort,available&~newshort)<cap_target:return None
        return new_used,newshort,f,total
    def snapshot(placements,state,trial):
        ns,S,F,fact=state
        possible=full&~(F|ns|excluded|S)
        W=[]
        for i,irow,signid in placements:
            select=opts[i][irow];v,a0=select[3:5];sa,sv=divmod((signid-1)%4,2)
            W.append({'orbit':i,'signed_id':signid,'v':labels[v],'a':labels[a0],'sign_a':sa,'sign_v':sv})
        return {'trial':trial,'placed':len(W),'short_count':S.bit_count(),'further_short_candidates':possible.bit_count(),
                'selected':W,'relaxed_global_incidence_and_112_count':True,'ambient_completion_proved':False}
    def write():
        out={'sample':323,'seed':a.seed,'trials_finished':trial+1,'best':best,'other_packings':row_archive,
             'post_filter_geometry_domains':[len(g)for g in opts], 'surviving_orientations':[sum(len(r[5]) for r in g)for g in opts],
             'active_sparse_clauses':len(rules),'fresh_nonshort_443':True,'clique_threshold':a.clique_threshold,'forward_check_every_unassigned_support':a.require_future,'four_known_exclusion_masks':a.latest_masks,'ambient_completion_proved':False}
        target=a.output.with_suffix('.tmp');target.write_bytes(packed(out)+b'\n');target.replace(a.output)
    for trial in range(a.trials):
        placements=[];state=empty
        if elite and trial%8:
            old=rng.choice(elite[:min(len(elite),8)])[2]
            keep=rng.sample(old,rng.randint(max(0,len(old)-12),max(0,len(old)-2)))
            for i,j,sid in keep:
                sig=next(f for k,f in opts[i][j][5] if k==sid)
                state=enter(state,opts[i][j],sig)
                check(state is not None,'Repair inherited an invalid subset')
                placements.append((i,j,sid))
        pending=set(range(36))-{i for i,j,sid in placements}
        while pending:
            ns,S,F,facts=state;gates=(ns|S,ns|F)
            live={}
            for i in pending:
                viable=[j for j,r in enumerate(opts[i]) if not (r[0]&gates[0] or r[1]&gates[1] or r[2]&S)]
                if viable:live[i]=viable
            if not live:break
            i=min(live,key=lambda k:len(live[k])*rng.uniform(.55,1.8))
            pending.remove(i)
            choices=live[i];rng.shuffle(choices)
            # Prefer reuse of an already short direction while permitting
            # different feasible cap shapes after each large-neighbourhood move.
            choices.sort(key=lambda j:(opts[i][j][1]&S).bit_count()+rng.random()*2,reverse=True)
            viable=[]
            for j in choices[:64]:
                r=opts[i][j];variants=list(r[5]);rng.shuffle(variants)
                for sid,sig in variants:
                    nextstate=enter(state,r,sig)
                    if nextstate is not None:
                        free=(full&~(nextstate[0]|nextstate[2]|excluded)).bit_count()
                        minlive=0
                        if a.require_future and pending:
                            earlier=nextstate[0]|nextstate[1];reject=nextstate[0]|nextstate[2]
                            widths=[]
                            for other in pending:
                                n=0
                                for jj in live.get(other,[]):
                                    option=opts[other][jj]
                                    if not(option[0]&earlier or option[1]&reject or option[2]&nextstate[1]):
                                        n+=1
                                        if n==9:break
                                widths.append(n)
                                if n==0:break
                            minlive=min(widths)
                            if minlive==0:continue
                        score=free+minlive*4+rng.random()*45
                        viable.append((score,j,sid,nextstate));break
                if len(viable)>=4:break
            if not viable:
                if a.require_future:break
                continue
            _,j,sid,state=max(viable,key=lambda u:u[0]);placements.append((i,j,sid))
        rank=(len(placements),-state[1].bit_count())
        fingerprint=tuple(sorted((i,j)for i,j,s in placements))
        if fingerprint not in unique:
            unique.add(fingerprint);elite.append((rank,rng.random(),placements));elite.sort(reverse=True);elite=elite[:14]
            row=snapshot(placements,state,trial)
            if rank>metric:
                metric=rank;best=row
                print('trial',trial,'selected',rank[0],'short directions',-rank[1],'available',row['further_short_candidates'],flush=True)
                write()
            if len(row_archive)<8:row_archive.append(row)
            elif rank[0]>=max(r['placed'] for r in row_archive)-1:
                row_archive[rng.randrange(len(row_archive))]=row
        if trial%15==14:write()
        if rank[0]==36:break
    write()


def options():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('canonical','algebra','crosswalk','shortdomain','clauses','expanded','output'):
        p.add_argument('--'+n,type=Path,required=True)
    p.add_argument('--seed',type=int,required=True);p.add_argument('--trials',type=int,default=64)
    p.add_argument('--clique-threshold',type=int,default=0,help='Use a secant clique cover once fewer than this many cap directions remain eligible')
    p.add_argument('--require-future',action='store_true')
    p.add_argument('--latest-masks',action='store_true')
    p.set_defaults(physical=False)
    return p.parse_args()


if __name__=='__main__':
    search(options())
