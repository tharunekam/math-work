"""Repair incidence holes using exact mixed low-coupled and high-midpoint groups."""
from collections import defaultdict,namedtuple
from itertools import combinations
from pathlib import Path
import argparse,json,random,time
from paired_cap import geometry
from three_bridge import pole_table
from translated_sat import cycle_sets

Row=namedtuple('Row','mask edges key score forwards reverses primary joint')

def run(args):
    here=Path(__file__).parent;C,base,bulk,O,I,g=geometry(True,False)
    slots={s:i for i,s in enumerate([(v,0)for v in O]+[(v,1)for v in I])}
    def row(edges,key=None):
        es=tuple(sorted(map(tuple,edges)));m=sum((1<<slots[a,0])+(1<<slots[b,1])for a,b in es)
        if key is None:return Row(m,es,None,len(es),0,0,0,0)
        if isinstance(key,int):return Row(m,es,key,len(es)-1,0,0,0,1)
        p=key[1:]==(1,True);f=key[2] and not p
        return Row(m,es,key,5*int(f),int(f),int(not key[2]),int(p),0)
    hh={};named={};known=base+bulk
    for path in (here/'wide104.tiles.json',here/'C181-paired-quints.json'):
        for raw in json.loads(path.read_text()):
            es=tuple(sorted(map(tuple,raw)))
            if all(a in O and b in I and b!=143 for a,b in es) and not cycle_sets(known+list(es)):hh[es]=row(es)
    for key,es in g.items():named[key]=row(es,key)
    for i,rec in enumerate(json.loads(args.joint.read_text())):
        es=rec['edges'];named[i]=row(es,i)
    library=list(hh.values())+list(named.values());rng=random.Random(args.seed);start=time.monotonic();neighborhoods=0;nodes=0
    def split(es):
        es=tuple(sorted(es))
        if not es:return []
        if es in hh:return [hh[es]]
        for n in (3,4,5):
            for t in combinations(es,n):
                if t not in hh:continue
                remaining=tuple(e for e in es if e not in t)
                if not pole_table(remaining):return [hh[t]]+split(remaining)
        return [row(es)]
    def unpack(r):
        by=defaultdict(list)
        for a,b in r['hh_edges']:by[a+b].append((a,b))
        return [x for es in by.values()for x in split(es)]+[named[r['center'],1,True]]+[named[tuple(k)]for k in r['optional_rows']]+[named[j]for j in r.get('joint_ids',[])]
    def output(sel):
        primary=[x for x in sel if x.primary];assert len(primary)==1
        es=[e for x in sel for e in x.edges];cap=base+es
        if cycle_sets(known+es):return None
        assert not pole_table(cap)
        ps=sum(x.forwards for x in sel);assert ps==sum(x.reverses for x in sel)
        h=[e for x in sel if x.key is None for e in x.edges];joint=[x for x in sel if x.joint];achieved=sum(x.score for x in sel)
        usedO={a for a,b in es if a>=0};usedI={b for a,b in es if b>=0};assert len(usedO)==3+achieved and len(usedI)==2+achieved
        result={'score':achieved,'hh_count':len(h),'hh_edges':h,'center':primary[0].key[0],'optional_rows':[x.key for x in sel if x.forwards or x.reverses],'joint_ids':[x.key for x in joint],'joint_edges':[e for x in joint for e in x.edges],'missing_out':sorted({a for a in O if a>=0}-usedO),'missing_in':sorted({b for b in I if b>=0}-usedI)}
        if achieved==100:
            assert result['missing_in']==[143] and len(result['missing_out'])==1 and result['missing_out']!=[143]
            (here/'upper-candidate.json').write_text(json.dumps({'C':C,'source':143,'sink':result['missing_out'][0],'edges':cap})+'\n')
        return result
    current=json.loads(args.hint.read_text());best=current;args.output.write_text(json.dumps(current)+'\n')
    while time.monotonic()-start<args.seconds:
        before=unpack(current);static=list(dict.fromkeys(library+before));bucket=defaultdict(list)
        for x in static:
            blockers=sum(1<<j for j,r in enumerate(before)if r.mask&x.mask)
            if blockers.bit_count()<=args.release:bucket[blockers].append(x)
        subsets=[s for n in range(1,args.release+1)for s in combinations(range(len(before)),n)];rng.shuffle(subsets);changed=False
        current_joint=len(current.get('joint_ids',[]));seek_joint=args.target_joint>current_joint;threshold=current['score']-(args.sacrifice+1 if seek_joint else 0)
        for release in subsets:
            if time.monotonic()-start>=args.seconds:break
            neighborhoods+=1;mask=sum(1<<j for j in release);pool=list(bucket[0]);s=mask
            while s:pool+=bucket[s];s=(s-1)&mask
            kept=[x for j,x in enumerate(before)if j not in release];v=sum(x.score for x in kept);f=sum(x.forwards for x in kept);r=sum(x.reverses for x in kept);p=sum(x.primary for x in kept);jnt=sum(x.joint for x in kept)
            if v+sum(x.score for x in pool)<=threshold:continue
            rng.shuffle(pool);pool.sort(key=lambda x:-x.joint if seek_joint else 0);chosen=[];steps=0;answer=None
            def dfs(i,m,v,f,r,p,jnt):
                nonlocal steps,nodes,answer
                steps+=1;nodes+=1
                if answer is not None or steps>1800:return
                if p==1 and f==r and v>threshold and(not seek_joint or jnt>current_joint):
                    answer=output(kept+chosen)
                    if answer is not None:return
                for t in range(i,len(pool)):
                    x=pool[t]
                    if m&x.mask or p+x.primary>1 or max(f+x.forwards,r+x.reverses)+jnt+x.joint>13:continue
                    chosen.append(x);dfs(t+1,m|x.mask,v+x.score,f+x.forwards,r+x.reverses,p+x.primary,jnt+x.joint);chosen.pop()
                    if answer is not None or steps>1800:return
            dfs(0,0,v,f,r,p,jnt)
            if answer:
                current=answer;args.output.with_suffix('.walk.json').write_text(json.dumps(answer)+'\n')
                if current['score']>best['score']:best=current;args.output.write_text(json.dumps(current)+'\n')
                print('score',current['score'],'joints',len(current['joint_ids']),'best',best['score'],'neighborhoods',neighborhoods,flush=True);changed=True;break
        if not changed or current['score']==100:break
    print('done',best['score'],neighborhoods,nodes,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--hint',required=True,type=Path);p.add_argument('--joint',required=True,type=Path);p.add_argument('--output',required=True,type=Path);p.add_argument('--seconds',type=int,default=150);p.add_argument('--release',type=int,default=5);p.add_argument('--target-joint',type=int,default=0);p.add_argument('--sacrifice',type=int,default=2);p.add_argument('--seed',type=int,default=834);run(p.parse_args())
