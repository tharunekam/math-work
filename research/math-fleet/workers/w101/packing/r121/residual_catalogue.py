"""Test residual squares after up to four pairwise-disjoint proved geometric inventories."""
import argparse
import json
import subprocess
import sys
from collections import Counter
from math import isqrt
from balance import build_pool, check_box

def candidates(patches,n,minimum,maximum,anchors,budget):
    total=n*(n+1)*(n+2)//3
    full=(1<<n)-1
    rows=[]
    for (parent,side,labels),pieces in patches.items():
        if parent or labels[-1]>n or len(set(labels))!=len(labels):continue
        rows.append((sum(1<<(k-1) for k in labels),side,pieces))
    rows.sort(key=lambda x:(-x[0].bit_count(),-x[1],x[0]))
    max_order=max(x[0].bit_count() for x in rows)
    seen=set()
    checked=0
    truncated=False
    def visit(start,mask,area,used):
        nonlocal checked,truncated
        if checked>=budget:
            truncated=True;return
        checked+=1
        count=n-mask.bit_count()
        if used and minimum<=count<=maximum:
            s=isqrt(area)
            if s*s==area and 16<=s<=256 and s%2==0 and (full^mask).bit_length()<s:
                res=(full^mask)
                if res not in seen:
                    seen.add(res)
                    yield used,s,res
        if len(used)>=anchors or count<minimum+7 or (anchors-len(used))*max_order+maximum<count:
            return
        for i in range(start,len(rows)):
            m,s,_=rows[i]
            if m&mask or m.bit_count()>count-minimum:continue
            yield from visit(i+1,mask|m,area-s*s,used+(i,))
            if truncated:return
    return rows,visit(0,0,total,()),lambda:(checked,truncated)

def run(patches,solver,n,minsize,maxsize,maxanchors,pathlimit,packlimit):
    rows,cands,read_stats=candidates(patches,n,minsize,maxsize,maxanchors,pathlimit)
    stats=Counter();hits=[]
    for chosen,side,rest in cands:
        inv=[i+1 for i in range(rest.bit_length()) if rest&(1<<i)]
        if len(inv)>63:continue
        output=subprocess.check_output([solver,str(side),str(packlimit),*map(str,inv)],text=True).splitlines()
        status,nodes=output[0].split()
        stats[status]+=1
        case={'n':n,'residual_side':side,'residual':inv,
              'anchors':[rows[i][0] for i in chosen],'status':status,'nodes':int(nodes)}
        hits.append(case)
        if status=='WITNESS':
            geom=[tuple(map(int,line.split())) for line in output[1:]]
            check_box(side,side,geom)
            answer=[(rows[i][1],rows[i][2]) for i in chosen]+[(side,geom)]
            all_labels=[piece[0] for s,pp in answer for piece in pp]
            assert len(answer)>=2 and sorted(all_labels)==list(range(1,n+1))
            for s,pp in answer:check_box(s,s,pp)
            print(json.dumps({'n':n,'certified_geometry':answer}),flush=True)
            break
    visited,truncated=read_stats()
    return dict(n=n,anchors_tested=visited,anchor_search_truncated=truncated,counts=dict(stats),cases=hits)

if __name__=='__main__':
    from complements import load_catalog
    parser=argparse.ArgumentParser()
    parser.add_argument('solver');parser.add_argument('--low',type=int,default=42);parser.add_argument('--high',type=int,default=64)
    parser.add_argument('--cap',type=int,default=96);parser.add_argument('--minsize',type=int,default=7);parser.add_argument('--maxsize',type=int,default=24)
    parser.add_argument('--anchors',type=int,default=3);parser.add_argument('--nodes',type=int,default=20000);parser.add_argument('--pack',type=int,default=1500000)
    args=parser.parse_args()
    pool=build_pool(args.solver,args.cap,load_catalog())
    for n in range(args.low,args.high+1):
        if n%4!=1:print(json.dumps(run(pool,args.solver,n,args.minsize,args.maxsize,args.anchors,args.nodes,args.pack)),flush=True)
