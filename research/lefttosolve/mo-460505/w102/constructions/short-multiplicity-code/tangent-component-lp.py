"""Rational dual audit for the incidence and isolated-component census together."""
from fractions import Fraction
import importlib.util
import json
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("pointwise",here/"tangent-pointwise-lp.py")
pointwise=importlib.util.module_from_spec(spec);spec.loader.exec_module(pointwise)


def data():
    tests=pointwise.conditions()
    geometric=pointwise.types()
    # Four integers give degree populations (4,3,2,1); the last gives a lower
    # bound for total disjoint incidences contributed by that isolated component.
    blocks=[(5,0,0,0,141),(1,3,0,1,78),(1,0,4,0,36),(1,0,2,2,36),(1,0,0,4,0)]
    for row in geometric:
        triple,k,j,weight,quad,shared=row
        cuts=[pointwise.cut(row,test) for test in tests]
        # The pure degree-two triple-line triangles never lie in regular-centered components.
        cuts += [-int(k==3),-int(k==2 and not triple),-int(k==1),-3*j]
        yield row,weight,1,int(k==4),cuts
    for i,(r,s,t,u,lower) in enumerate(blocks):
        yield ("component",i),0,0,-r,[0]*len(tests)+[s,t,u,lower]


def main():
    allrows=list(data())
    if len(sys.argv)>1:
        import numpy as np
        from scipy.sparse import csc_matrix
        from scipy.optimize import linprog
        A=csc_matrix(np.array([r[4] for r in allrows]).T)
        result=linprog([-r[1] for r in allrows],A_ub=A,b_ub=np.zeros(A.shape[0]),
             A_eq=csc_matrix([[r[i] for r in allrows] for i in (2,3)]),b_eq=[1.,0.],method="highs")
        assert result.success,result.message
        frac=lambda x:str(Fraction(x).limit_denominator(1000000))
        cert={"upper":frac(-result.eqlin.marginals[0]),"regular":frac(-result.eqlin.marginals[1]),
              "ineq":{str(i):frac(-v) for i,v in enumerate(result.ineqlin.marginals) if v < -1e-9},
              "extreme_positive_types":[[r[0],float(x)] for r,x in zip(allrows,result.x) if x>1e-9]}
        (here/"tangent-component-dual.json").write_text(json.dumps(cert,indent=2)+'\n')
    cert=json.loads((here/"tangent-component-dual.json").read_text());upper=Fraction(cert["upper"])
    regular=Fraction(cert["regular"]);dual={int(k):Fraction(v) for k,v in cert["ineq"].items()}
    assert all(v>=0 for v in dual.values())
    tight=0
    for row,score,mass,reg,cuts in allrows:
        slack=upper*mass+regular*reg+sum(v*cuts[k] for k,v in dual.items())-score
        assert slack>=0,(row,slack)
        tight+=(slack==0)
    print(json.dumps({"finite_plane_types":len(allrows)-5,"component_types":5,"active_cuts":len(dual),
          "tight_types":tight,"mean_weight":str(upper),"square_sum_upper":str(24*upper),
          "integer_even_upper":2*(int(24*upper)//2)}))


if __name__=="__main__":main()
