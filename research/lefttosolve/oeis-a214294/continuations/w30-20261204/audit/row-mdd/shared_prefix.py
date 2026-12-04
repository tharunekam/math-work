"""Represent all upper-hole-cost prefix overhangs by shared four-way subgraphs."""
from functools import lru_cache
from pathlib import Path
import hashlib,json,sys,time,zlib,gc
from budget_cap import run
from budget_patterns import pre,seam
from row_mdd import Relation
from certify_caps import packet,varint

def joiner(d):
    @lru_cache(None)
    def concat(a,b):
        if not a or not b:return 0
        if a==1:return b
        if b==1:return a
        return d.mk(d.level[a]+d.level[b],tuple(concat(x,b) for x in d.nodes[a]))
    return concat

def prefices(geo,F,md,budgets):
    concat=joiner(md)
    single=[md.mk(1,tuple(int(i==j) for i in range(4))) for j in range(4)]
    @lru_cache(None)
    def half(j,b,u,v,reverse):
        if not j:return int(b==u==v==0)
        kids=[0]*4
        for p in range(b+1):
            if not F[j-1][p]:continue
            for olda,oldb,_,label in pre(geo,F[j-1][p],(u,v),b-p):
                old=half(j-1,p,olda,oldb,reverse)
                kids[label]=md.union(kids[label],old)
        if reverse:return md.mk(j,tuple(kids))
        result=0
        for k,child in enumerate(kids):
            result=md.union(result,concat(child,single[k]))
        return result
    roots=[];stats=[];start=time.monotonic()
    for cost in budgets:
        pairs=[];joinroots=set()
        for w in range(2,cost-1):
            for e in range(2,cost-w+1):
                n,seq,_=seam(geo,F[16][w],F[15][e],cost-w-e)
                pairs.append((w,e,n))
                for u,v,p,q in seq:
                    left=half(16,w,u,v,False);right=half(15,e,p,q,True)
                    lab16=(u|q)>>geo.h;lab17=(v|p)>>geo.h
                    tail=concat(single[lab16],concat(single[lab17],right))
                    joinroots.add(concat(left,tail))
        queue=list(sorted(joinroots))
        while len(queue)>1:
            new=[md.union(queue[i],queue[i+1]) for i in range(0,len(queue)-1,2)]
            if len(queue)%2:new.append(queue[-1])
            queue=new
        root=queue[0] if queue else 0;roots.append(root);md.frontier_ids.add(root)
        record=dict(cost=cost,pairs=pairs,unique_joins=len(joinroots),overhangs=md.count(root),
                   half_subproblems=half.cache_info().currsize,retained_nodes=len(md.retained()),seconds=time.monotonic()-start)
        print(json.dumps(record),flush=True);stats.append(record)
    return roots,stats

def main():
    h,B=map(int,sys.argv[1:3]);out=Path(sys.argv[3]);t=time.monotonic();geo,F,_=run(h,B-2,True)
    geo.unique.clear();geo.union_cache.clear();gc.collect()
    md=Relation(1);md.frontier_ids={0};roots,hist=prefices(geo,F,md,list(range(4,B+1)))
    ns,_=packet(md);remap={n:i for i,n in enumerate([0,1]+md.retained())}
    raw=b'CAP1'+varint(len(ns))+ns+varint(len(roots))+b''.join(varint(remap[v]) for v in roots)
    data=zlib.compress(raw,9);out.write_bytes(data)
    print(json.dumps(dict(raw=len(raw),compressed=len(data),sha256=hashlib.sha256(data).hexdigest(),seconds=time.monotonic()-t)))
if __name__=='__main__':main()
