"""Check integral homology of the compact example by integer simplex boundaries."""
from itertools import combinations
import json
from compact153 import compact_model


def simplex_boundary(column):
    return [(column[:i]+column[i+1:],(-1)**i) for i in range(len(column))]


def rank_and_units(columns):
    sparse={}
    for j,c in enumerate(columns):
        for r,w in simplex_boundary(c):
            sparse.setdefault(r,{})[j]=w
    rank=0
    while sparse:
        degrees={}
        for row in sparse.values():
            for j in row:degrees[j]=degrees.get(j,0)+1
        options=[((len(row)-1)*(degrees[j]-1),r,j) for r,row in sparse.items() for j,w in row.items() if abs(w)==1]
        if not options:
            from sympy import Matrix
            from sympy.matrices.normalforms import smith_normal_form
            from sympy.polys.domains import ZZ
            keep=sorted(degrees)
            tail=Matrix([[row.get(j,0) for j in keep] for row in sparse.values()])
            smith=smith_normal_form(tail,domain=ZZ)
            diagonal=[abs(int(smith[i,i])) for i in range(min(smith.shape)) if smith[i,i]]
            return rank+len(diagonal),[d for d in diagonal if d!=1]
        _,pivot,column=min(options)
        source=sparse.pop(pivot)
        for r,row in list(sparse.items()):
            if column not in row:continue
            scale=row[column]*source[column]
            for j,w in source.items():
                new=row.get(j,0)-scale*w
                if new:row[j]=new
                elif j in row:del row[j]
            if not row:del sparse[r]
        rank+=1
    return rank,[]


def reduced_homology(top):
    dim=max(map(len,top))-1
    faces=[sorted({r for t in top for r in combinations(t,i+1)}) for i in range(dim+1)]
    ranks=[];torsion=[]
    for i in range(dim+1):
        r,t=rank_and_units(faces[i]);ranks.append(r);torsion.append(t)
    betti=[len(cell)-ranks[j]-(ranks[j+1] if j<dim else 0) for j,cell in enumerate(faces)]
    return list(map(len,faces)),ranks,betti,torsion


if __name__=="__main__":
    tets,cap,fiber=compact_model()
    X=reduced_homology([*tets,cap]);F=reduced_homology(fiber)
    assert F[2]==[0]*3 and F[3]==[[],[],[3]]
    assert X[2]==[0]*4 and X[3]==[[] for _ in range(4)]
    print(json.dumps({"fiber":F,"capped_torus":X,"actual_cap":cap}))
