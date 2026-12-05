"""Refine only the unresolved children of a previously checked ten-class certificate."""
from pathlib import Path
import json,sys
from compact import P,simplex,verify
from refine import descend
def improve(vs,old,depth,seed,extra,budget):
    if 'policies' in old:return old
    if 'children' not in old:
        return descend(vs,depth,seed,budget,min(8,depth+extra))
    i,j=old['edge'];mid=tuple((x+y)//2 for x,y in zip(vs[i],vs[j]))
    a,b=vs.copy(),vs.copy();a[j]=mid;b[i]=mid
    return {'edge':[i,j],'children':[improve(a,old['children'][0],depth+1,seed+8681,extra,budget),
                                    improve(b,old['children'][1],depth+1,seed+1879,extra,budget)]}
def run(src,extra,budget):
    file=Path(src);out=file.with_name('deep-'+file.name)
    done=json.loads(out.read_text()) if out.exists() else {}
    for k,old in json.loads(file.read_text()).items():
        if k in done or verify(int(k),old)[1]==0:continue
        tree=improve(simplex(int(k)),old,0,883*int(k)+23,extra,budget)
        stats=verify(int(k),tree);done[k]=tree
        out.with_suffix('.tmp').write_text(json.dumps(done,separators=(',',':'))+'\n')
        out.with_suffix('.tmp').replace(out)
        print(k,stats,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
