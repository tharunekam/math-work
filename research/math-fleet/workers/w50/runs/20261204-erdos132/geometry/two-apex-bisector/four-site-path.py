"""The only two-color four-site pattern without a two-apex base is a four-vertex path."""
from itertools import combinations,permutations
from pathlib import Path
from collections import Counter
import json,runpy,sys
home=Path(__file__).resolve().parent
base=runpy.run_path(str(home/'kite-five-marked.py'));R=base['R'];t,v,w=R.gens()
pairs=list(combinations(range(4),2))
path={(0,1),(1,2),(2,3)}
def canon(E):
    return min(tuple(int(tuple(sorted((u[i],u[j]))) in E) for i,j in pairs) for u in permutations(range(4)))
def enum():
    seen=Counter()
    for mask in range(64):
        E={uv for i,uv in enumerate(pairs) if mask>>i&1}
        c=lambda i,j:tuple(sorted((i,j))) in E
        has=any(all(c(i,k)==c(j,k) for k in range(4) if k not in (i,j)) for i,j in pairs)
        seen[has]+=1
        if not has:assert canon(E)==canon(path)
    return [seen[False],seen[True]]
def run():
    p=1000081;h=5;phi=w**4+w**3+w*w+w+1
    root=next(y for y in (pow(g,(p-1)//h,p) for g in range(1,p)) if y!=1)
    pts=[((w**i)%phi,(w**((-i)%5))%phi) for i in range(4)]+[(t,v)]
    for a,b in [(432464,163342),(54327,86421),(73423,71451)]:
        ev=lambda f:int(f(a,b,root))%p
        try:r=base['grade'](pts,phi,p,ev);break
        except ArithmeticError:continue
    else:raise ArithmeticError('no good residue')
    return dict(ordered_graph_counts=enum(),p=p,cyclotomic=root,split_x=a,split_y=b,**r)
if __name__=='__main__':
    r=run();Path(sys.argv[1]).write_text(json.dumps(r,separators=(',',':'))+'\n');print(r)
