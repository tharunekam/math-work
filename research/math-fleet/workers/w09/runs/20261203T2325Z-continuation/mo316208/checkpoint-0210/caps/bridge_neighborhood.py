"""Local exact packing of neutral high rows and symbolic long-bridge rows."""
from bridge_egypt import patterns
from bridge_residues import verify, full_slots, slots_of, strand_map
from bridge_cap import HERE, frozen
from search_cap import candidates, tile_library
from diagram_cap import blocked
from collections import defaultdict, Counter
from itertools import product
import json,sys,time,random,argparse
from pathlib import Path

def make(C,previous,K):
    need=sorted(full_slots(C));h=len(need);roof=max(u for u,z in need);index={p:i for i,p in enumerate(need)}
    bits={};rows=[];masks=[];high=[];seen={}
    def bit(k):
        if k not in bits:bits[k]=h+len(bits)
        return bits[k]
    def add(es):
        es=tuple(sorted(es))
        if es in seen:return seen[es]
        ss=slots_of(es)
        if len(ss)!=len(set(ss)) or any(s not in index for s in ss):return
        if any((b,a) in es for a,b in es):return
        if len({a for a,b in es if a<0})!=sum(a<0 for a,b in es) or len({b for a,b in es if b<0})!=sum(b<0 for a,b in es):return
        hs=sum(1<<index[s] for s in ss);rc=hs
        for a,b in es:
            if a<0:rc|=1<<bit(('lowout',a))
            if b<0:rc|=1<<bit(('lowin',b))
            rc|=1<<bit(('pair',min(a,b),max(a,b)))
        i=len(rows);rows.append(es);masks.append(rc);high.append(hs);seen[es]=i;return i
    seedindexes=[]
    for es in previous:
        if all(min(e)>=0 for e in es):
            gs=defaultdict(list)
            for a,b in es:gs[a+b].append((a,b))
            seedindexes.append(tuple(add(row) for row in gs.values()))
    if any(any(v is None for v in vs) for vs in seedindexes):raise ValueError('conflicting historical cap')
    for es,_ in candidates(C,tile_library(34,5),json.loads((HERE/'fullodd63.json').read_text()),False,need):add(es)
    lib=patterns(roof,K);ne=set(need)
    for u,kind in need:
      for l,shapes in lib.items():
        direction=1 if kind==0 else -1;sides=[]
        for center,sg in ((u-l,direction),(u+l,-direction)):
            qopts=[[(center-sg*d,center+sg*d) for d in sh] for sh in shapes]
            sides.append([q for q in qopts if all((a,0) in ne and (b,1) in ne for a,b in q)])
        for a,b in product(*sides):add([(u,-l) if not kind else (-l,u),*a,*b])
    from bridge_joined_tiles import joined,check
    for js in joined(need,K):
        check(js);add(js)
    library=HERE/'pure-long-library.jsonl'
    if library.exists():
        for line in library.read_text().splitlines():
            atom=json.loads(line);original=atom['edges'];width=atom['span'];ml=atom['max_l']
            for scale in range(1,min(K//ml,roof//width)+1):
                for reflect,reverse in product((False,True),repeat=2):
                    for base in range(roof-scale*width+1):
                        translated=[]
                        for a,b in original:
                            u,l,forward=(a,-b,True)if b<0 else (b,-a,False)
                            u=base+scale*(width-u if reflect else u);l*=scale
                            translated.append((u,-l)if forward^reverse else (-l,u))
                        add(translated)
    for initial in previous:
        if all(min(e)>=0 for e in initial):continue
        initial=set(initial)
        # Recover neutral groups of earlier witnessed packings atomically.
        from bridge_local_cp import groups
        for g in groups(initial):add(g)
        by_edge=defaultdict(list)
        for i,row in enumerate(rows):
            if all(e in initial for e in row):
                for e in row:by_edge[e].append(i)
        for arr in by_edge.values():arr.sort(key=lambda r:len(rows[r]))
        def recover(es):
            if not es:return []
            e=min(es,key=lambda x:len(by_edge[x]))
            for r in by_edge[e]:
                if all(v in es for v in rows[r]):
                    rs=recover(es-set(rows[r]))
                    if rs is not None:return [r,*rs]
        rs=recover(initial);assert rs is not None;seedindexes.append(tuple(rs))
    cols=defaultdict(int)
    for i,m in enumerate(masks):
        while m:
            lo=m&-m;j=lo.bit_length()-1;m-=lo;cols[j]|=1<<i
    clashes=[]
    for m in masks:
        v=0
        while m:
            lo=m&-m;j=lo.bit_length()-1;m-=lo;v|=cols[j]
        clashes.append(v)
    return need,rows,high,cols,clashes,seedindexes

def search(a):
    rng=random.Random(a.seed)
    seeds=[q for p in a.files for l in Path(p).read_text().splitlines() if (q:=json.loads(l))['C']==a.C]
    if not seeds:raise ValueError('no warm start')
    C=a.C;need,rows,hi,cols,conf,seeds=make(C,[[tuple(e)for e in q['edges']]for q in seeds],a.K)
    h=len(need);allh=(1<<h)-1;allrows=(1<<len(rows))-1;t0=time.monotonic();ct=Counter();best=h+1;pool=defaultdict(list);seen=set()
    def merge(vs):
        m=0
        for r in vs:m|=hi[r]
        return m
    def save(vs):
        nonlocal best
        vs=tuple(sorted(vs))
        if vs in seen:return False
        seen.add(vs);hm=allh^merge(vs);score=hm.bit_count();p=pool[score];p.append(vs)
        if len(p)>70:p.pop(rng.randrange(len(p)))
        if score>best:return True
        es=[e for r in vs for e in rows[r]];missing=[p for j,p in enumerate(need) if hm>>j&1]
        cyc=blocked(C,set(es),0);lr=[e for e in es if min(e)<0]
        if score<best or (score==best and lr and ct['examples']<8):
            best=score;ct['examples']+=1
            rec=dict(C=C,seed=a.seed,remaining=score,missing=missing,bridges=lr,cycles=len(cyc),edges=sorted(es),rows=[rows[r] for r in vs])
            with open(a.out,'a')as f:print(json.dumps(rec),file=f)
            print(json.dumps({k:v for k,v in rec.items() if k not in ('edges','rows')}),flush=True)
        if score<=2 and all(sum(d==t for u,d in missing)<=1 for t in (0,1)):
            src=next((u for u,d in missing if d),None);sink=next((u for u,d in missing if not d),None)
            if src is not None and src==sink:return True
            info=verify(C,es,src,sink,True,True,True,True)
            dst=HERE/f'bridge-packing-cover-{C}-{a.seed}.json'
            if not cyc:info['ports']=strand_map(C,es,src,sink)
            dst.write_text(json.dumps({'C':C,'source':src,'sink':sink,'edges':sorted(es),'cycles':cyc,**info},indent=2)+'\n')
            if not cyc:print('CERTIFICATE',dst,flush=True);sys.exit(0)
        return True
    for s in seeds:save(s)
    while time.monotonic()-t0<a.seconds:
        levels=sorted(l for l,p in pool.items() if p);level=levels[min(len(levels)-1,int(rng.expovariate(1.2)))];s=rng.choice(pool[level]);base=allh^merge(s);holes=[u for j,(u,k) in enumerate(need) if base>>j&1]
        cut=rng.choice([2,3,4,4,5,5,6,7,8,10,12]);center=rng.choice(holes);noise=rng.uniform(3,25);mode=rng.randrange(4)
        def dist(row):
            if mode==0:return rng.random()
            vs=[v for e in rows[row] for v in e if v>=0]
            if mode==1:return abs(sum(vs)/len(vs)-center)+noise*rng.random()
            if mode==2:return min(abs(v-center) for v in vs)+noise*rng.random()
            return min(abs(v-x) for v in vs for x in holes)+noise*rng.random()
        release=sorted(s,key=dist)[:cut];fixed=set(s)-set(release);active=allrows
        if rng.random()<.8:
            # Anchor one new row covering a previously missing high slot. Release
            # all rows conflicting with that anchor and keep the anchor fixed.
            j=rng.choice([j for j in range(h) if base>>j&1]);op=cols[j];options=[]
            while op:
                b=op&-op;op-=b;options.append(b.bit_length()-1)
            selected_mask=sum(1<<r for r in s)
            if options:
                if len(options)>65:options=rng.sample(options,65)
                def penalty(r):
                    old=conf[r]&selected_mask;lost=0
                    while old:
                        z=old&-old;old-=z;lost+=hi[z.bit_length()-1].bit_count()
                    return lost-hi[r].bit_count()+rng.uniform(0,10)
                forced=min(options,key=penalty)
                fixed={r for r in fixed if not(conf[forced]>>r&1)}
                fixed.add(forced)
        for v in fixed:active &= ~conf[v]
        free=allh^merge(fixed);target=level-rng.choice([-3,-2,-1,0,0,1,1,2,2,3]);target=max(0,target)
        stop=time.monotonic()+a.local;ct['calls']+=1;started=time.monotonic();attempt=0
        def dfs(free,avail,exc,ans):
            nonlocal attempt
            attempt+=1
            if attempt%512==0 and time.monotonic()>stop:return False
            if not free:return save(tuple(fixed)+tuple(ans))
            c=free;cnt=10**8;piv=None;opts=0
            while c:
                lo=c&-c;j=lo.bit_length()-1;c-=lo;options=avail&cols[j];n=options.bit_count()
                if not n:
                    if exc==0:return False
                    exc-=1;free^=lo
                elif n<cnt:cnt=n;piv=lo;opts=options
            if not free:return save(tuple(fixed)+tuple(ans))
            ids=[]
            while opts:
                lo=opts&-opts;ids.append(lo.bit_length()-1);opts-=lo
            rng.shuffle(ids)
            ids.sort(key=lambda r:-(hi[r].bit_count()+rng.random()*4))
            for r in ids:
                if dfs(free&~hi[r],avail&~conf[r],exc,ans+[r]):return True
                if attempt%32==0 and time.monotonic()>stop:return False
            if exc and dfs(free^piv,avail&~cols[piv.bit_length()-1],exc-1,ans):return True
            return False
        result=dfs(free,active,target,[]);ct['feasible']+=result
    print(json.dumps({'C':C,'best_missing_slots':best,'row_count':len(rows),'states':len(seen),'counts':ct,'seconds':round(time.monotonic()-t0,2)}),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('files',nargs='+');p.add_argument('--C',type=int,required=True);p.add_argument('--K',type=int,default=24);p.add_argument('--seconds',type=float,default=120);p.add_argument('--local',type=float,default=.08);p.add_argument('--seed',type=int,default=1);p.add_argument('--out',required=True);search(p.parse_args())
