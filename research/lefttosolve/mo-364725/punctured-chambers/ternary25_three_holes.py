"""Check rank-two periods of the four 25-tetrahedron cores with extra free H2."""
from fractions import Fraction
from itertools import combinations
from math import gcd
import json
from pathlib import Path
from ternary25_adjacent import data
from five_set_exchanges_29 import matrix,binary_rows,boundary,inverse,vertices
from classify_cores import determinant

def det(a):
    try:
        return determinant(a)
    except StopIteration:
        return 0

def signed_cofactors(a):
    cols=len(a[0])
    assert len(a)==cols-1
    return [(-1)**j*det([row[:j]+row[j+1:] for row in a]) for j in range(cols)]

def main():
    records=[]
    counts={}
    for i,row in enumerate(data()):
        F=row['top_simplices'];R,A=matrix(F);edges,lower=matrix(R)
        chosen=binary_rows(lower)
        lower_cols=binary_rows(list(zip(*[lower[k] for k in chosen])))
        private_coords=[x for x in range(len(R)) if x not in lower_cols]
        if len(private_coords)==len(F):continue
        v=max(F).bit_length()
        assert len(private_coords)==len(F)+1 and len(chosen)==len(edges)-v+1
        assert abs(det([[lower[k][c] for c in lower_cols] for k in chosen]))==1
        all_faces=[sum(1<<j for j in s) for s in combinations(range(v),4)]
        extra=[s for s in all_faces if s not in F and set(boundary(s))<=set(R)]
        passes=0; tested=0
        for it,t in enumerate(F):
            if not row['nullvector'][it]:continue
            for r in boundary(t):
                holes=[s for s in extra if r&s==r]
                for s,u in combinations(holes,2):
                    tested+=1
                    G=[x for x in F if x!=t]+[t,s,u]
                    cols=[boundary(g) for g in G]
                    ambient=[[col.get(R[k],0) for col in cols] for k in private_coords]
                    cof=signed_cofactors(ambient)
                    if gcd(*cof)!=1:continue
                    z=cof[-3:]
                    assert gcd(*z)==1
                    # For each common apex select literal outside rows whose
                    # three seam determinants give a primitive normal vector.
                    charts=[]
                    F0=G[:-3]
                    for a in vertices(r):
                        bits=1<<a
                        seam=[f^bits for f in (t,s,u)]
                        allowed=[g for g in R if not bits&g and g not in seam]
                        M=[[col.get(g,0) for col in cols[:-3]] for g in allowed]
                        b=binary_rows(M)
                        assert len(b)==len(F0)-1
                        D=[det([M[k]for k in b]+[[col.get(g,0) for col in cols[:-3]]]) for g in seam]
                        # Up to independent physical row orientations, the
                        # numbers are this same primitive relative relation.
                        if all(abs(x)==abs(y) for x,y in zip(D,z)):
                            charts.append(dict(apex=a,private=[allowed[k]for k in b],dets=D))
                    records.append(dict(core=i,t=t,s=s,u=u,kernel=z,charts=charts))
                    passes+=len(charts)==3
        counts[i]=[tested,passes]
    print("tested and fully certified",counts,"primitive tuples",len(records),flush=True)
    print("number of successful physical apexes",{k:sum(len(a['charts'])==k for a in records) for k in range(4)})
    Path("ternary25-three-hole-rows.json").write_text(json.dumps(records,separators=(",",":"))+"\n")
if __name__=="__main__":
    main()
