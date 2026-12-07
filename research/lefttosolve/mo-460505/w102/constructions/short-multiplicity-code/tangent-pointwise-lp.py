"""Search for exact rational dual bounds on a maximal short's projected configuration."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
import sys


def types():
    rows=[]
    for quad in combinations_with_replacement(range(1,10),4):
        weight=sum(quad)
        for triple, k, marked in [(False,i,i) for i in range(5)]+[(True,2,1)]:
            j=19+k-weight
            if j<0:continue
            for shared in sorted({tuple(quad[i] for i in selected) for selected in combinations(range(4),marked)}):
                rows.append((triple,k,j,weight,quad,shared))
    return rows


def conditions():
    checks=[]
    for triple in (False, True):
        for w in range(1,10):
            v=10+int(triple)-w
            for t in range((v+1)//2):
                checks.append((triple,w,t))
    return checks


def cut(row, test):
    triple,k,j,weight,quad,shared=row
    conditional,w,t=test
    if conditional!=triple:return 0
    v=10+int(triple)-w
    n=shared.count(w)
    if j<=t:return (2 if triple else 1)*n
    if j>=v-t:return -n
    return 0


def main():
    tests=conditions();rows=types()
    if len(sys.argv)==2 and sys.argv[1]=='--solve':
        import numpy as np
        from scipy.optimize import linprog
        from scipy.sparse import csc_matrix
        mat=csc_matrix([[cut(row,test) for row in rows] for test in tests])
        result=linprog([-r[3] for r in rows],A_ub=mat,b_ub=np.zeros(len(tests)),
            A_eq=csc_matrix([np.ones(len(rows))]),b_eq=[1.],bounds=(0,None),method="highs")
        assert result.success,result.message
        dual={str(i):str(Fraction(-v).limit_denominator(100000)) for i,v in enumerate(result.ineqlin.marginals) if v < -1e-9}
        upper=str(Fraction(-result.eqlin.marginals[0]).limit_denominator(100000))
        cert={"inequality_multipliers":dual,"mean_bound":upper,
              "extreme_positive_types":[[r,float(x)] for r,x in zip(rows,result.x) if x>1e-9]}
        Path("tangent-pointwise-dual.json").write_text(json.dumps(cert,indent=2)+'\n')
    cert=json.loads(Path("tangent-pointwise-dual.json").read_text())
    dual={int(i):Fraction(v) for i,v in cert["inequality_multipliers"].items()}
    upper=Fraction(cert["mean_bound"])
    assert all(v>=0 for v in dual.values())
    slacks=[]
    for row in rows:
        val=upper+sum(d*cut(row,tests[i]) for i,d in dual.items())-row[3]
        assert val>=0,(row,val)
        slacks.append(val)
    bound=24*upper
    integral=2*(int(bound)//2)
    print(json.dumps({"types":len(rows),"cuts":len(tests),"active_cuts":len(dual),"tight_types":slacks.count(0),
                      "mean_upper":str(upper),"square_sum_upper":str(bound),"even_upper":integral}))


if __name__=="__main__":main()
