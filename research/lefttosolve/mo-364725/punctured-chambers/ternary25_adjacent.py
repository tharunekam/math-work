from itertools import combinations
from collections import Counter
import json
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/"nine-vertex-peeling"))
sys.path.insert(0,str(here.parent/"stellar-coarse"))
from five_set_exchanges_29 import matrix,binary_rows,inverse,vertices,boundary
from classify_cores import determinant

def data():
    path=here.parent/"stellar-coarse"/"cores25.jsonl"
    return [j for l in path.read_text().splitlines()
            if (j:=json.loads(l)).get("prime_divisor")==3]

def prepare():
    inputs=[]
    stats=Counter()
    for i,j in enumerate(data()):
        F=j["top_simplices"]; R,A=matrix(F); n=len(F); v=max(F).bit_length()
        rr,m=matrix(R); selected=binary_rows(m)
        cols=binary_rows(list(zip(*[m[k] for k in selected])))
        if len(selected)!=len(rr)-v+1:
            stats["lower rational/binary hole"]+=1; continue
        sdet=determinant([[m[k][c] for c in cols]for k in selected])
        if abs(sdet)!=1:
            stats["no first lower unit"]+=1;continue
        if len(R)-len(selected)!=n:
            stats["upper level has free complement"]+=1;continue
        qq=binary_rows(A); d,inv=inverse([A[k]for k in qq])
        if abs(d)!=3:
            stats["upper first determinant not three"]+=1;continue
        stats["verified Moore"]+=1
        YY=[]
        for h in combinations(range(v),4):
            s=sum(1<<u for u in h)
            if s in F:continue
            S=boundary(s)
            if not set(S)<=set(R):continue
            q=[S.get(R[k],0)for k in qq]
            x=[sum(a*b for a,b in zip(row,q)) for row in inv]
            if any(sum(a*b for a,b in zip(row,x))!=S.get(r,0) for r,row in zip(R,A)):
                continue
            for ix,t in enumerate(F):
                u=3*x[ix]
                if (s&t).bit_count()!=3 or u.denominator!=1 or int(u)%3==0:continue
                # Full support on this particular removed top suffices for a
                # rank-one torsion-free puncture.
                if not j["nullvector"][ix]:continue
                YY.append([t,s,int(u)])
        stats["adjacent pairs"]+=len(YY)
        inputs.append(dict(core=i,facets=F,holes=YY))
    Path("ternary25-adjacent-inputs.json").write_text(json.dumps(inputs,separators=(",",":")))
    print(stats,flush=True)
if __name__=="__main__":
    if sys.argv[1:]==["--emit"]:
        for row in json.loads(Path("ternary25-adjacent-inputs.json").read_text()):
            for t,s,a in row["holes"]:
                print(row["core"],len(row["facets"]),t,s,a,*row["facets"])
    else:
        prepare()
