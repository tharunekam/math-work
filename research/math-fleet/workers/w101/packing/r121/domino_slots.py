"""Fill primitive domino-square slots with independently validated ordinary oblongs."""
import argparse
from collections import Counter,defaultdict
from itertools import combinations
import json
from pathlib import Path
import subprocess
from half_squares import load_oblongs
from balance import check_box


def half_catalog(short_sides, executable, budget, replacements):
    halves={}
    for side in sorted(short_sides):
        table={}
        def add(boxes):
            ls=[k for k,*_ in boxes];mask=sum(1<<(k-1) for k in ls)
            if len(set(ls))!=len(ls) or mask in table:return
            check_box(side,2*side,boxes);table[mask]=boxes
        if side==1:add([(1,0,0,1,2)])
        else:
            A=[[(side-1,0,0,side,side-1)]]+[[(k,y,x,h,w) for k,x,y,w,h in g] for g in replacements.get(side-1,())]
            B=[[(side,0,0,side,side+1)],*replacements.get(side,())]
            for u in A:
                for v in B:add(u+[(k,x,y+side-1,w,h) for k,x,y,w,h in v])
        completed=0
        if side<=64:
            for corner in range(1,side+1):
                result=subprocess.run([executable,str(side),str(corner),str(budget)],check=True,capture_output=True,text=True)
                if result.stderr.startswith("EXHAUSTED"):completed+=1
                for line in result.stdout.splitlines():
                    v=list(map(int,line.split()))
                    boxes=[tuple(v[i:i+5]) for i in range(1,len(v),5)]
                    assert v[0]==sum(1<<(k-1) for k,*_ in boxes)
                    add(boxes)
        halves[side]=table
        print(json.dumps({"half":side,"inventories":len(table),"corners_exhausted":completed}),flush=True)
    return halves

def fill(scale,base_size,slots,halves,maximum,cap):
    side=scale*base_size
    ordered=sorted(slots,key=lambda p:len(halves[p[0]*scale]))
    chosen=[];out={};nodes=0;capped=False
    def go(i,used):
        nonlocal nodes,capped
        if i==len(ordered):
            if used in out:return
            boards=[]
            for (k,x,y,w,h),m in zip(ordered,chosen):
                for q,a,b,ww,hh in halves[k*scale][m]:
                    if w>h:a,b,ww,hh=b,a,hh,ww
                    boards.append((q,scale*x+a,scale*y+b,ww,hh))
            check_box(side,side,boards)
            assert len(boards)==used.bit_count()
            out[used]=(side,boards)
            return
        if nodes>=cap:capped=True;return
        nodes+=1
        k=ordered[i][0]*scale
        for m in halves[k]:
            if m&used or m.bit_length()>maximum:continue
            chosen.append(m);go(i+1,used|m);chosen.pop()
            if capped:break
    go(0,0)
    return out,nodes,capped

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("solver");p.add_argument("--max-scale",type=int,default=5)
    p.add_argument("--cap",type=int,default=100000);p.add_argument("--maximum",type=int,default=110)
    p.add_argument("--per-corner",type=int,default=85000)
    p.add_argument("--out",required=True);a=p.parse_args()
    rec=json.loads(Path(__file__).with_name("domino-48-anchor.json").read_text())
    slots=rec["dominoes"];base=rec["primitive_side"]
    short={t[0]*s for s in range(1,a.max_scale+1) for t in slots}
    known=load_oblongs(max(short))
    halves=half_catalog(short,a.solver,a.per_corner,known);all_rows={}
    for scale in range(1,a.max_scale+1):
        rows,nodes,capped=fill(scale,base,slots,halves,a.maximum,a.cap)
        print(json.dumps({"scale":scale,"squares":len(rows),"states":nodes,"capped":capped}),flush=True)
        all_rows.update(rows)
    import gzip
    with gzip.open(a.out,"wt",encoding="utf8") as f:
        for m,(s,g) in all_rows.items():
            print(json.dumps([str(m),s,"domino-slot",g],separators=(",",":")),file=f)
    print(json.dumps({"distinct":len(all_rows)}),flush=True)
