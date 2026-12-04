"""Reoptimize small released sets around an integral paired-cap incumbent."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import argparse,json,random,time
from paired_cap import geometry
from three_bridge import pole_table
from translated_sat import cycle_sets


def solve(args):
    here=Path(__file__).parent;C,base,bulk,O,I,gadgets=geometry();index={s:i for i,s in enumerate([(v,0)for v in O]+[(v,1)for v in I])}
    def record(edges,key=None):
        m=sum((1<<index[a,0])+(1<<index[b,1]) for a,b in edges)
        return (m,tuple(edges),key)
    library=[]
    stock=json.loads((here/'wide104.tiles.json').read_text())
    if args.quints:stock+=json.loads((here/'C181-paired-quints.json').read_text())
    for raw in stock:
        es=list(map(tuple,raw))
        if any(a not in O or b not in I or a==131 or b==143 for a,b in es):continue
        if not cycle_sets(bulk+base+es):library.append(record(es))
    for key,es in gadgets.items():
        if key[1:]==(1,True) and not args.move_center:continue
        library.append(record(es,key))
    rng=random.Random(args.seed);start=time.monotonic();neighborhoods=0;nodes=0
    current=json.loads(args.hint.read_text());current.setdefault('score',current['hh_count']);current.setdefault('optional_rows',[]);current.setdefault('center',9)
    best_record = current.copy()
    args.output.write_text(json.dumps(current)+'\n')
    while time.monotonic()-start<args.seconds:
        external=json.loads(args.hint.read_text())
        if external.get('score',0)>best_record['score']:current=external;best_record=current.copy();args.output.write_text(json.dumps(current)+'\n')
        want_pairs = args.diversify and len(current['optional_rows'])<2*args.max_pairs
        goal = current['score'] - (args.sacrifice + 1 if want_pairs else 0)
        center=current['center'];fixed=bulk+base+gadgets[center,1,True];required_mask=record(gadgets[center,1,True])[0]
        groups=defaultdict(list)
        for a,b in current['hh_edges']:groups[a+b].append((a,b))
        incumbent=[record(es) for es in groups.values()]+[record(gadgets[tuple(key)],tuple(key))for key in current['optional_rows']]
        if args.move_center:
            incumbent.append(record(gadgets[center,1,True],(center,1,True)))
            fixed=bulk+base;required_mask=0
        def is_primary(key):return key is not None and key[1:]==(1,True)
        def extra_forward(key):return key is not None and key[2] and not is_primary(key)
        by_mask=defaultdict(list)
        allrows=list(dict.fromkeys(library+incumbent))
        for row in allrows:
            m,es,key=row
            if m&required_mask:continue
            conflict=sum(1<<j for j,old in enumerate(incumbent)if old[0]&m)
            if conflict.bit_count()<=args.release:by_mask[conflict].append(row)
        releases=[subset for n in range(1,args.release+1) for subset in combinations(range(len(incumbent)),n)];rng.shuffle(releases);improved=False
        for release in releases:
            if time.monotonic()-start>args.seconds:break
            if json.loads(args.hint.read_text()).get('score',0)>best_record['score']:improved=True;break
            neighborhoods+=1;mask=sum(1<<j for j in release);pool=list(by_mask[0]);s=mask
            while s:pool.extend(by_mask[s]);s=(s-1)&mask
            kept=[r for j,r in enumerate(incumbent)if j not in release];base_h=sum(len(es) for m,es,key in kept if key is None);base_f=sum(extra_forward(key) for m,es,key in kept);base_r=sum(key is not None and not key[2] for m,es,key in kept)
            if base_h+sum(len(es)for m,es,k in pool if k is None)+5*min(args.max_pairs,base_f+sum(extra_forward(k) for m,es,k in pool),base_r+sum(k is not None and not k[2]for m,es,k in pool))<=goal:continue
            rng.shuffle(pool);pool.sort(key=lambda r:0 if r[2] is not None else 1);chosen=[];local_nodes=0;answer=None
            def attempt(i,used,h,f,r,mandatory):
                nonlocal local_nodes,nodes,answer
                local_nodes+=1;nodes+=1
                if answer is not None or local_nodes>1400:return
                if mandatory==1 and f==r and h+5*f>goal and (not want_pairs or f>len(current['optional_rows'])//2):
                    sel=kept+chosen;edges=[e for _,es,_ in sel for e in es]
                    if not cycle_sets(fixed+edges):
                        actual_center=next((key[0]for _,_,key in sel if is_primary(key)),center)
                        assert not pole_table(base+([] if args.move_center else gadgets[center,1,True])+edges)
                        answer={'hh_count':h,'score':h+5*f,'center':actual_center,'hh_edges':[e for _,es,key in sel if key is None for e in es],'optional_rows':[key for _,_,key in sel if key is not None and not is_primary(key)]};return
                for j in range(i,len(pool)):
                    row=pool[j];m,es,key=row
                    if m&used:continue
                    nf=f+extra_forward(key);nr=r+int(key is not None and not key[2]);nm=mandatory+is_primary(key);
                    if nf>args.max_pairs or nr>args.max_pairs or nm>1:continue
                    chosen.append(row);attempt(j+1,used|m,h+(len(es)if key is None else 0),nf,nr,nm);chosen.pop()
                    if answer is not None or local_nodes>1400:return
            attempt(0,0,base_h,base_f,base_r,sum(is_primary(key)for _,_,key in kept) if args.move_center else 1)
            if answer:
                current=answer
                if current['score']>best_record['score']:best_record=current.copy();args.output.write_text(json.dumps(current)+'\n')
                args.output.with_suffix('.walk.json').write_text(json.dumps(current)+'\n');print(current['score'],current['hh_count'],len(current['optional_rows'])//2,'after',neighborhoods,'neighborhoods',flush=True);improved=True;break
        if not improved:break
        if current['score']==100:
            selected=base+gadgets[current['center'],1,True]+[tuple(e)for e in current['hh_edges']]+[e for k in current['optional_rows'] for e in gadgets[tuple(k)]]
            (here/'upper-candidate.json').write_text(json.dumps({'C':C,'edges':selected,'source':143,'sink':131})+'\n');break
    print('final',current['score'],neighborhoods,nodes,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--hint',type=Path,required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--seconds',type=int,default=90);p.add_argument('--release',type=int,default=3);p.add_argument('--max-pairs',type=int,default=4,choices=range(13));p.add_argument('--seed',type=int,default=318);p.add_argument('--diversify',action='store_true');p.add_argument('--move-center',action='store_true');p.add_argument('--quints',action='store_true');p.add_argument('--sacrifice',type=int,default=2);solve(p.parse_args())
