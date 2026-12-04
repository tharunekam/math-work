"""Universal row-band language inclusion by all physical one-column moves."""
from functools import lru_cache
from pathlib import Path
import json,sys,time,zlib
from row_mdd import Relation
from language_dag import build

def groups(h):
    basis=[(0,0,0)]
    choices=[]
    for i in range(h):
        here=[]
        for end_r in (0,2):
            for end_c in (0,2):
                here.append(tuple(sum(1<<(i+r) for r in range(3) if c==end_c or r==end_r) for c in range(3)))
        choices.append(here)
    for here in choices:
        basis=basis+[
           (a|x,b|y,c|z) for a,b,c in basis for x,y,z in here
           if not (a&x or b&y or c&z)]
    return sorted(set(basis))
def load_language(d,p):
    raw=p.read_bytes();a=json.loads(zlib.decompress(raw) if p.name.endswith('zlib') else raw)
    masks={int(m,16) for t in a for m in t['masks']}
    words={sum(((x>>c&1)+2*(x>>(33+c)&1))<<(2*c) for c in range(33)) for x in masks}
    return build(d,words,33)
def verify(d,src,dst,h,hole_cost):
    span=h+2;word=(1<<span)-1;inside=(1<<h)-1
    candidates=groups(h);assert candidates[0]==(0,0,0)
    @lru_cache(None)
    def moves(state,pre,last):
        u,v=state&word,state>>span;rows=set()
        for a,b,c in candidates[:1] if last else candidates:
            if a&u or b&v or (a|u)&pre:continue
            finished=u|a|pre
            debt=h-(finished&inside).bit_count()
            if debt<=hole_cost:rows.add(((v|b)|(c<<span),(finished>>h)&3,debt))
        return tuple(sorted(rows))
    examined=0
    @lru_cache(None)
    def all_paths(s,t,state,rem):
        nonlocal examined
        if not s:return True
        if s==1:return state!=0 or rem!=0 or t==1
        last=d.level[s]<=2
        for pre,n in enumerate(d.nodes[s]):
            if not n:continue
            for new,over,inc in moves(state,pre,last):
                if inc>rem:continue
                nt=d.nodes[t][over] if t else 0
                examined+=1
                if not all_paths(n,nt,new,rem-inc):
                    return False
        return True
    started=time.monotonic()
    assert all_paths(src,dst,0,hole_cost)
    return dict(band_height=h,charged=hole_cost,input_node=src,output_node=dst,groups=len(candidates),
                composite_obligations=all_paths.cache_info().currsize,physical_column_signatures=moves.cache_info().currsize,
                examined_edges=examined,seconds=time.monotonic()-started)
def main():
    low,high,middle,final,out=map(Path,sys.argv[1:])
    d=Relation(1);roots=[load_language(d,p) for p in (low,high,middle,final)]
    a,b,c,e=roots
    result=[verify(d,a,0,2,0),verify(d,a,c,2,1),verify(d,b,c,2,0),verify(d,c,e,5,0)]
    print(json.dumps(result));out.write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
