"""Independent exact replay of every vertex, edge subdivision and quadratic leaf.
The face file originates from exact cyclic vertex clipping and pulling triangulation.
This program verifies the weighted energy packet separately from that coverage proof.
"""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations_with_replacement
from pathlib import Path
import json,os
DATA=Path(os.environ.get("W160_RESULT","nine-result"))
E=((0,6),(0,7),(0,8),(1,5),(1,7),(1,8),(2,4),(2,6),(2,8),(3,4),(3,5),(3,8),(4,7),(5,6))
SCALE=1920

@lru_cache(maxsize=150000)
def edge(x,y):return sum(x[i]*y[j]+x[j]*y[i] for i,j in E)

def run():
    faces_path=DATA/"face-certificate.json"
    f=json.loads(faces_path.read_text());V=f["vertices_deci_thirds"]
    assert len(V)==38 and all(len(a)==9 and sum(a)==30 and min(a)>=0 for a in V)
    assert all(sum(x*y for x,y in zip(row,a))>=0 for row in f["base"] for a in V)
    stats={"simplices":0,"midpoint_splits":0,"leaves":0,"policies":0,"coefficient_checks":0,"missing":[]}
    hashed=sha256()
    def check(points,node):
        if "unresolved" in node:return False
        if "children" in node:
            i,j=node["edge"];assert 0<=i<j<9 and len(node["children"])==2
            a,b=points[i],points[j];mid=tuple((x+y)//2 for x,y in zip(a,b))
            assert all(x+y==2*m for x,y,m in zip(a,b,mid))
            left=points.copy();right=points.copy();left[j]=mid;right[i]=mid
            stats["midpoint_splits"]+=1
            l=check(left,node["children"][0]);r=check(right,node["children"][1]);return l and r
        pol=[(F(q),list(map(tuple,s))) for q,s in node["policies"]]
        assert sum(q for q,s in pol)==1 and min(q for q,s in pol)>0
        for _,ss in pol:
            assert len(ss)==9
            for w,s in zip(points,ss):
                assert len(s)==9 and all(isinstance(x,int) and 0<=x<=cap for x,cap in zip(s,w))
                assert 2*sum(s)==SCALE
        for i,j in combinations_with_replacement(range(9),2):
            assert 25*sum(q*edge(s[i],s[j]) for q,s in pol)<=SCALE*SCALE
            stats["coefficient_checks"]+=1
        stats["leaves"]+=1;stats["policies"]+=len(pol)
        return True
    for j,ss in enumerate(f["simplices"]):
        src=DATA/f"cell-{j}.json"
        if not src.exists():stats["missing"].append(j);continue
        b=src.read_bytes();hashed.update(sha256(b).digest())
        points=[tuple(x*(SCALE//30) for x in V[i]) for i in ss]
        if check(points,json.loads(b)):stats["simplices"]+=1
        else:stats["missing"].append(j)
    stats["face_sha256"]=sha256(faces_path.read_bytes()).hexdigest()
    stats["ordered_cell_digest"]=hashed.hexdigest()
    return stats

if __name__=="__main__":
    stats=run();(DATA/"energy-receipt.json").write_text(json.dumps(stats,indent=2)+"\n");print(json.dumps(stats))
    if stats["missing"]:raise SystemExit("incomplete energy coverage")
