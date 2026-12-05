"""Independent full-chain integer homology check of the 82-vertex original."""
from collections import Counter
import json
from three_prime_interface import carrier
from puncture_unit_rows import oriented_boundary, members

def smith_ones(columns):
    rows={}
    for col,t in enumerate(columns):
        for r,sgn in oriented_boundary(t):
            rows.setdefault(r,{})[col]=sgn
    rows=list(rows.values())
    rank=0
    while True:
        best=None
        for i,row in enumerate(rows):
            for col,v in row.items():
                if abs(v)==1 and (best is None or len(row)<best[0]):
                    best=(len(row),i,col)
                    break
            if best is not None and best[0]==1:break
        if best is None:break
        _,i,col=best
        pivot=rows.pop(i)
        sign=pivot.pop(col)
        for row in rows:
            factor=row.pop(col,0)*sign
            if factor:
                for j,value in pivot.items():
                    new=row.get(j,0)-factor*value
                    if new:row[j]=new
                    else:row.pop(j,None)
        rank+=1
    remaining=[r for r in rows if r]
    if remaining:
        from sympy import Matrix,ZZ
        from sympy.matrices.normalforms import smith_normal_form
        ids=sorted(set().union(*(r.keys()for r in remaining)))
        matrix=Matrix([[r.get(j,0)for j in ids]for r in remaining])
        diag=smith_normal_form(matrix,domain=ZZ)
        entries=[abs(diag[i,i])for i in range(min(diag.shape))if diag[i,i]]
        if any(n!=1 for n in entries):
            raise ValueError(("torsion",entries))
        return rank+len(entries),[matrix.rows,matrix.cols]
    return rank,[0,0]

def main():
    tops,*_=carrier()
    layers={4:tops}
    for d in (3,2,1,0):
        layers[d]=sorted({r for c in layers[d+1]for r,_ in oriented_boundary(c)})
    ranks={};residual={}
    for dim,group in sorted(layers.items()):
        ranks[dim],residual[dim]=smith_ones(group)
    for dim,c in layers.items():
        assert len(c)==ranks[dim]+ranks.get(dim+1,0)
    assert ranks[0]==1
    print("f-vector",[len(layers[i]) for i in range(5)])
    print("reduced signed boundary Smith ranks",[ranks[i] for i in range(5)])
    print("residues after signed unit eliminations",residual)
    print("all nonzero Smith entries one; all reduced integral homology groups zero")
if __name__=="__main__":main()
