"""Derive exact 66-bit interface languages with forward/backward row automata."""
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys
import time
from row_mdd import Relation,SHAPES

def roots(d,holes):
    target=[(1<<d.h)-1]*33
    for r,c in holes:
        if r<d.h:target[c]&=~(1<<r)
    f=d.sequence(holes)
    @lru_cache(None)
    def pull(p,n,q,t,tail):
        if not p or not n or not q:return 0
        if p==1:return int(n==1 and q&1!=0)
        lev=d.level[p];inside=lev>2;kids=[]
        for i,k in enumerate(d.nodes[p]):
            insideStates=0
            if k:
                for out,nq in d.local(q,inside and not tail,t&1 if inside else 2,i):
                    dst=d.nodes[n][out]
                    if dst:insideStates=d.union(insideStates,pull(k,dst,nq,t>>1,tail))
            kids.append(insideStates)
        return d.mk(lev,tuple(kids))
    b=[0]*34;b[33]=d.zero
    for j in reversed(range(33)):b[j]=pull(f[j],b[j+1],1,target[j],j>=31)
    return target,f,b,pull.cache_info().currsize

def enumerate_pairs(d,root):
    if not root:return
    if root==1:
        yield (0,0);return
    for digit,child in enumerate(d.nodes[root]):
        for a,b in enumerate_pairs(d,child):yield (2*a+(digit&1),2*b+(digit>>1))

def labels(h,src,dst,target,tail):
    u,v=src;a,b=dst
    # Explicit local choices and carry, independent of MDD image construction.
    now={(0,0)}
    for row in range(h+2):
        new=set()
        for carry,label in now:
            l=carry%8;k=carry//8
            for top,mid,nxt in SHAPES if row<h and not tail else SHAPES[:1]:
                if l&top or k&mid:continue
                g=l|top;x=g&1;y=(g>>1)&1;z=g>>2
                ub=(u>>row)&1;vb=(v>>row)&1
                if ub&x or vb&y:continue
                if ((a>>row)&1)!=(vb|y) or ((b>>row)&1)!=z:continue
                final=ub|x
                if row<h and final!=((target>>row)&1):continue
                lbl=label if row<h else label+(final<<(row-h))
                new.add(((k|mid)+8*nxt,lbl))
        now=new
        if not now:break
    return {l for q,l in now if q==0}

def interface_language(d,outD,holes):
    target,f,b,nkey=roots(d,holes)
    live=[list(enumerate_pairs(d,x)) for x in b]
    language={(0,0):1}
    edges=0
    for j in reversed(range(33)):
        prev={}
        for s in live[j]:
            kids=[0]*4
            for t in live[j+1]:
                opts=labels(d.h,s,t,target[j],j>=31)
                for k in opts:
                    kids[k]=outD.union(kids[k],language[t]);edges+=1
            prev[s]=outD.mk(33-j,tuple(kids))
        language=prev
    return language[(0,0)],f,live,nkey,edges

def run():
    archive,outdir=map(Path,sys.argv[1:]);a=json.loads(archive.read_bytes())
    d=Relation(16);out=Relation(1);out.frontier_ids={0}
    start=time.monotonic();report=[];whole=0
    for i,s in enumerate(a['direct']):
        root,f,live,keys,edges=interface_language(d,out,s['holes'])
        assert [d.count(x) for x in f]==s['forward_counts']
        assert list(map(len,live))==s['viable_counts']
        expected={int(v,16) for v in s['masks']}
        got={u+(v<<33) for u,v in enumerate_pairs(out,root)}
        assert got==expected and len(got)==out.count(root)
        whole=out.union(whole,root)
        out.frontier_ids.add(root)
        report.append(dict(upper_case=i,interfaces=len(got),backward_memo=keys,peak_viable=max(map(len,live)),
                   labelled_transitions=edges,root=root,hash=hashlib.sha256(b''.join(x.to_bytes(9,'big') for x in sorted(got))).hexdigest()))
    out.frontier_ids.add(whole)
    data=dict(cases=report,exact_masks_sum=sum(x['interfaces'] for x in report),distinct_union=out.count(whole),
              retained_output_nodes=len(out.retained()),all_output_nodes=len(out.nodes)-2,
              wall_seconds=time.monotonic()-start)
    (outdir/'symbolic-interfaces.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(data))
if __name__=='__main__':run()
