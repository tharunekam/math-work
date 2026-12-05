"""Cover 1..N with verified squares and one small, initially unknown square.

The exact-cover branching either consumes a known square containing a rare
unassigned label, or reserves that label for the unknown square. Complete
square-area residual inventories are solved independently in the skyline program.
"""
import argparse,json,subprocess
from functools import lru_cache
from math import isqrt
from collections import Counter
from balance import build_pool,check_box
from bouwkamp import generate
from complements import load_catalog
from pinwheels import compositions

def search(n,atlas,solver,unknown_budget,node_budget,packing_budget,case_budget):
    rows=[m for m in atlas if m.bit_length()<=n and m!=(1<<n)-1]
    by_label=[0]*n
    for j,m in enumerate(rows):
        r=m
        while r:
            b=r&-r;by_label[b.bit_length()-1]|=1<<j;r^=b
    @lru_cache(8192)
    def conflict(idx):
        r=rows[idx];blocked=0
        while r:
            b=r&-r;blocked|=by_label[b.bit_length()-1];r^=b
        return blocked
    stats=Counter();tested=set();cover=[];answer=None;examples=[]
    weights=[k*(k+1) for k in range(1,n+1)]
    def visit(todo,active,unknown,area):
        nonlocal answer
        if answer or stats['nodes']>=node_budget or stats['coordinates_tested']>=case_budget:return
        stats['nodes']+=1
        remaining=unknown_budget-unknown.bit_count()
        if remaining<0:return
        if not todo:
            if not unknown and len(cover)>=2:
                boards=[atlas[rows[i]] for i in cover]
                for size,tiles in boards:check_box(size,size,tiles)
                assert sorted(t[0] for _,g in boards for t in g)==list(range(1,n+1))
                answer=boards;return
            if len(cover)==0 or area<256 or unknown in tested:return
            s=isqrt(area)
            if s*s!=area or s%2 or s<=unknown.bit_length() or s>256:return
            tested.add(unknown);stats['coordinates_tested']+=1
            labels=[j+1 for j in range(n) if unknown>>j&1]
            out=subprocess.check_output([solver,str(s),str(packing_budget),*map(str,labels)],text=True).splitlines()
            status,nodes=out[0].split();stats[status]+=1
            if len(examples)<12:examples.append({'side':s,'labels':labels,'status':status,'nodes':int(nodes)})
            if status=='WITNESS':
                g=[tuple(map(int,line.split())) for line in out[1:]]
                boards=[(s,g),*(atlas[rows[i]] for i in cover)]
                for size,tiles in boards:check_box(size,size,tiles)
                assert sorted(t[0] for _,tiles in boards for t in tiles)==list(range(1,n+1)) and len(boards)>=2
                answer=boards
            return
        # Every deferred index will lie in one square whose side is even and
        # exceeds the largest deferred short edge. Bound its largest possible
        # area by adding the largest remaining admissible labels.
        high=area;r=todo
        for _ in range(remaining):
            if not r:break
            j=r.bit_length()-1;high+=weights[j];r^=1<<j
        side=max(16,unknown.bit_length()+1,isqrt(max(area-1,0))+1)
        side+=side%2
        if unknown and side*side>high:return
        opts=0;best=len(rows)+1;selected=0;r=todo
        while r:
            # High labels break ties first, since they have least room for a
            # later coordinate assignment in the reserved square.
            j=r.bit_length()-1;b=1<<j;r^=b
            linked=active&by_label[j];count=linked.bit_count()
            if count<best:
                best=count;opts=linked;selected=b
                if count==0:break
        if remaining and best<3:
            visit(todo^selected,active&~by_label[selected.bit_length()-1],unknown|selected,area+weights[selected.bit_length()-1])
        while opts and not answer and stats['nodes']<node_budget and stats['coordinates_tested']<case_budget:
            b=opts&-opts;idx=b.bit_length()-1;opts^=b
            cover.append(idx)
            # A known square may never use a previously deferred singleton.
            if not (rows[idx]&unknown):
                visit(todo^rows[idx],active&~conflict(idx),unknown,area)
            cover.pop()
        if remaining and best>=3:visit(todo^selected,active&~by_label[selected.bit_length()-1],unknown|selected,area+weights[selected.bit_length()-1])
    visit((1<<n)-1,(1<<len(rows))-1,0,0)
    return {'n':n,'counts':dict(stats),'sample':examples,'status':'WITNESS' if answer else 'LIMIT' if (stats['nodes']>=node_budget or stats['coordinates_tested']>=case_budget) else 'EXHAUSTED_MODEL',**({'squares':answer} if answer else {})}

def main():
    p=argparse.ArgumentParser();p.add_argument('solver');p.add_argument('--cap',type=int,default=96)
    p.add_argument('--from-n',type=int,default=39);p.add_argument('--to-n',type=int,default=96)
    p.add_argument('--residual-count',type=int,default=15);p.add_argument('--nodes',type=int,default=180000)
    p.add_argument('--packing',type=int,default=350000);p.add_argument('--cases',type=int,default=100)
    p.add_argument('--order',type=int,default=14);a=p.parse_args()
    pool=build_pool(a.solver,a.cap,load_catalog())
    atlas={sum(1<<(k-1) for k in labs):(s,g) for (parent,s,labs),g in pool.items() if not parent and len(set(labs))==len(labs)}
    del pool
    for m,(s,_,g) in generate(a.order,a.cap,13)[0].items():atlas[m]=(s,g)
    atlas.update(compositions(a.cap,16,250,4,24,70000))
    print(json.dumps({'catalogue':len(atlas)}),flush=True)
    for n in range(a.from_n,a.to_n+1):
        if n%4==1:continue
        row=search(n,atlas,a.solver,a.residual_count,a.nodes,a.packing,a.cases);print(json.dumps(row),flush=True)
        if row['status']=='WITNESS':break

if __name__=='__main__':main()
