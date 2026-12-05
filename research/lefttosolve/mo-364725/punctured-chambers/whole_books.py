"""Enumerate whole books of chambers simultaneously at each physical ridge."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import gzip
from ternary25_adjacent import data
from five_set_exchanges_29 import matrix,binary_rows,vertices,boundary
from classify_cores import determinant
from sympy import GF, Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

def main():
    counts=Counter()
    cases=[]
    for i,row in enumerate(data()):
        F=row["top_simplices"]; R,A=matrix(F); edges,m=matrix(R)
        lr=binary_rows(m)
        lc=binary_rows(list(zip(*[m[k] for k in lr])))
        assert abs(determinant([[m[k][j] for j in lc]for k in lr]))==1
        assert len(lr)==len(edges)-max(F).bit_length()+1
        old_coords=[k for k in range(len(R)) if k not in lc]
        free=len(old_coords)-len(F)
        assert free in (0,1)
        extra=[sum(1<<j for j in h) for h in combinations(range(max(F).bit_length()),4)]
        extra=[t for t in extra if t not in F and set(boundary(t))<=set(R)]
        for r in R:
            extra_r=[s for s in extra if r&s==r]
            if not extra_r:continue
            # Include t back when calculating the image of the full book.
            # These coordinate rows are an integral isomorphism on Z2.
            target=Matrix([[col.get(R[k],0) for col in map(boundary,F+extra_r)]
                           for k in old_coords])
            if free==0:
                # The base index is 3; adjoining the whole book saturates
                # iff the rank increases to full modulo three.
                _,piv=target.to_DM().convert_to(GF(3)).rref()
                saturates=len(piv)==target.rows
            else:
                sn=smith_normal_form(target,domain=ZZ)
                saturates=all(abs(sn[k,k])==1 for k in range(target.rows))
            for j,t in enumerate(F):
                if r&t!=r:continue
                if not row["nullvector"][j]:
                    counts["retains ternary cycle"]+=1;continue
                counts["books"]+=1
                if not saturates:
                    counts["Mayer Vietoris excludes"]+=1;continue
                E=[t]+extra_r
                cases.append(dict(core=i,facets=F,ridge=r,holes=E,period_rank=free+1))
                counts[f"{len(E)} holes, rank {free+1}"]+=1
    print(counts)
    with gzip.open("whole-books.in.gz","wt") as f:
        for c in cases:
            print(c["core"],c["period_rank"],c["ridge"],len(c["holes"]),*c["holes"],*c["facets"],file=f)
if __name__=="__main__":main()
