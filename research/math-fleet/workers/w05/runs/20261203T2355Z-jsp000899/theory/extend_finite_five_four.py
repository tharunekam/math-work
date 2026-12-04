"""All five-distance extensions in Q(sqrt(-3)) of the isolated five-site seeds."""
from fractions import Fraction as F
from itertools import combinations,product
from collections import Counter
from pathlib import Path
import json
from hexagon_five_extensions import valid,palette,norm,diff
from hexagon_five_budget_five import roots

def circumcenter(a,b,c):
    u,v=diff(b,a),diff(c,a)
    d=6*(u[0]*v[1]-u[1]*v[0])
    rhs,nxt=norm(b)-norm(a),norm(c)-norm(a)
    return (3*(rhs*v[1]-nxt*u[1])/d,(u[0]*nxt-v[0]*rhs)/d)
def candidates(seed,old):
    out={circumcenter(*t) for t in combinations(seed,3)}
    for a,b in combinations(seed,2):
        x,y=diff(b,a);q=norm((x,y))
        for v,w in product(old,repeat=2):
            s=(q+v-w)/(2*q)
            for t in roots((v/q-s*s)/3):
                out.add((a[0]+s*x-3*t*y,a[1]+s*y+t*x))
    return [p for p in sorted(out) if valid(seed+[p]) and len(palette(seed+[p]))<=5]
def witness(sites):
    return sum(n*(n-1)//2 for u in sites for n in Counter(norm(diff(u,v)) for v in sites if u!=v).values())
def main():
    path=Path(__file__).with_name('screen_five_four.jsonl')
    for i,row in enumerate(map(json.loads,path.open())):
        for shape in row['finite_K_realizations']:
            seed=[(F(a),F(b)) for a,b in shape['sites']]
            old=palette(seed);assert len(old)==4 and valid(seed)
            qs=candidates(seed,old);hist=Counter();hits=[];counts={}
            for k in (2,3):
                count=0
                for ss in combinations(qs,k):
                    V=seed+list(ss)
                    if not valid(V) or len(palette(V))>5:continue
                    count+=1
                    if k==3:
                        W=witness(V);hist[W]+=1
                        if W<=24:hits.append([list(map(str,p)) for p in V])
                counts[5+k]=count
            print(json.dumps({'class_id':i,'parameters':shape['parameters'],'six_sites':len(qs),'extensions':counts,'eight_site_W_histogram':dict(hist),'possible_residual_8_blocks':hits},sort_keys=True))
if __name__=='__main__':main()
