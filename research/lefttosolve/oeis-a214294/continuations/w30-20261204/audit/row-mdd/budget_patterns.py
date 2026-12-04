"""Recover every physical five-hole cap and two complete rows of overhang."""
from functools import lru_cache
from pathlib import Path
import hashlib,json,sys,time,zlib
from types import SimpleNamespace
from budget_cap import run
from row_mdd import SHAPES

def seam(d,a,b,budget):
    @lru_cache(None)
    def count(a,b,rem):
        if not a or not b or rem<0:return 0
        if a==1:return int(b==1 and rem==0)
        return sum(count(x,y,rem-cost) for _,_,x,y,cost in branches(a,b))
    def branches(a,b):
        for l,x in enumerate(d.nodes[a]):
            if not x:continue
            for r,y in enumerate(d.nodes[b]):
                if not y:continue
                rev=2*(r%2)+r//2
                if l&rev:continue
                consumed=(2-(l|rev).bit_count()) if d.level[a]>2 else 0
                yield l,r,x,y,consumed
    def each(a,b,rem):
        if a==1:
            yield 0,0,0,0
            return
        for l,r,x,y,c in branches(a,b):
            if count(x,y,rem-c):
                for u,v,p,q in each(x,y,rem-c):
                    yield 2*u+l%2,2*v+l//2,2*p+r%2,2*q+r//2
    c=count(a,b,budget)
    return c,(each(a,b,budget) if c else ()),count.cache_info().currsize

def pre(d,root,dest,cost):
    du,dv=dest
    @lru_cache(None)
    def tails(node,q,u,v,want):
        if not node or want<0:return ()
        if node==1:return ((0,0,0,0),) if q==0 and want==0 and not(u or v) else ()
        inside=d.level[node]>2
        l=q%8;high=q//8;res=set()
        for digit,child in enumerate(d.nodes[node]):
            if not child:continue
            a,b=digit%2,digit//2
            for top,mid,bot in SHAPES if inside else SHAPES[:1]:
                if l&top or high&mid:continue
                g=l|top;x=g&1;y=g>>1&1;z=g>>2
                if a&x or b&y or (b|y)!=u%2 or z!=v%2:continue
                final=a|x;hole=int(inside and not final)
                for ua,va,h,fh in tails(child,(high|mid)+8*bot,u//2,v//2,want-hole):
                    res.add((2*ua+a,2*va+b,2*h+hole,2*fh+int(not inside and final)))
        return tuple(res)
    return tuple((a,b,holes,cov>>d.h) for a,b,holes,cov in tails(root,0,du,dv,cost))

def main():
    archive,out=map(Path,sys.argv[1:3]);initial=time.monotonic();h=16
    if len(sys.argv)>3:
        from budget_witness import read,verify
        wire=Path(sys.argv[3]).read_bytes()
        raw=zlib.decompress(wire);verify(raw)
        h,B,nodes,level,front=read(raw);assert B==3
        d=SimpleNamespace(h=h,nodes=nodes,level=level)
    else:
        d,front,_=run(h,3,True)
    paircases=[]
    for wa,eb in ((2,2),(2,3),(3,2)):
        rem=5-wa-eb
        count,seq,keys=seam(d,front[16][wa],front[15][eb],rem)
        cases=list(seq);assert count==len(cases)
        paircases.append((wa,eb,cases))
        print('joins',wa,eb,len(cases),'keys',keys,flush=True)
    @lru_cache(None)
    def paths(j,budget,u,v):
        if j==0:return (((0,0),) if budget==u==v==0 else ())
        ans=set()
        for old in range(budget+1):
            r=front[j-1][old]
            if not r:continue
            for pu,pv,hc,f in pre(d,r,(u,v),budget-old):
                for holeWord,over in paths(j-1,old,pu,pv):
                    ans.add((holeWord|(hc<<((j-1)*h)),over|(f<<(2*(j-1)))))
        return tuple(ans)
    profiles={}
    for wa,eb,cases in paircases:
        for u,v,p,q in cases:
            west=paths(16,wa,u,v);east=paths(15,eb,p,q)
            cell16=u|q;cell17=v|p
            for wh,wo in west:
                for eh,eo in east:
                    rawholes=[(r,c) for c in range(16) for r in range(16) if wh>>(16*c+r)&1]
                    rawholes += [(r,32-c) for c in range(15) for r in range(16) if eh>>(16*c+r)&1]
                    rawholes += [(r,c) for c,packed in [(16,cell16),(17,cell17)]
                                 for r in range(16) if not (packed>>r&1)]
                    sig=tuple(sorted(rawholes));assert len(sig)==5
                    labels=[wo>>(2*c)&3 for c in range(16)]+[cell16>>h,cell17>>h]
                    labels += [eo>>(2*(32-c))&3 for c in range(18,33)]
                    mask=sum((z%2)<<c | (z//2)<<(33+c) for c,z in enumerate(labels))
                    profiles.setdefault(sig,set()).add(mask)
    outcomes=[dict(holes=list(k),masks=[f'{x:017x}' for x in sorted(v)]) for k,v in sorted(profiles.items())]
    encoded=(json.dumps(outcomes,separators=(',',':'))+'\n').encode()
    (out.parent/'weighted-five-patterns.json').write_bytes(encoded)
    a=json.loads(archive.read_bytes())
    archived={}
    def reflect(n):return sum(((n>>(r*33+c))&1)<<(r*33+32-c) for r in (0,1) for c in range(33))
    for item in a['direct']:
        holes=tuple(sorted(map(tuple,item['holes'])))
        masks={int(k,16) for k in item['masks']}
        archived[holes]=masks
        archived[tuple(sorted((r,32-c) for r,c in holes))]={reflect(n) for n in masks}
    assert profiles==archived,(len(profiles),len(archived))
    rows=[dict(holes=list(k),interfaces=len(v),sha256=hashlib.sha256(b''.join(x.to_bytes(9,'big') for x in sorted(v))).hexdigest())
          for k,v in sorted(profiles.items())]
    report=dict(physical_cap_count=len(profiles),total_masks=sum(map(len,profiles.values())),
                positive_seam_pairs=[dict(west=w,east=e,count=len(cs)) for w,e,cs in paircases],
                half_path_memo=paths.cache_info().currsize,profiles=rows,
                exact_output_sha256=hashlib.sha256(encoded).hexdigest(),
                seconds=time.monotonic()-initial)
    out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items() if k!='profiles'}))
if __name__=='__main__':main()
