#!/usr/bin/env python3
"""Independently validate a global relaxation witness, including every base/disjunctive row."""
import json,sys
from fractions import Fraction as F
from global_linear_moments import initial,separate,q
from known_moment_audit import value
from lazy_global_residual import V
def verify(data):
    nums=iter(data["M_upper_triangle_row_order"])
    w=[F(x,data["weights_denominator"]) for x in data["weights"]]
    env={"w%d"%i:w[i] for i in V}
    for i in V:
        for j in V[i:]:env[q(i,j)]=F(next(nums),data["denominator"])
    assert next(nums,None) is None
    base=[s for s in initial() if s.startswith("(assert ")]
    for k,s in enumerate(base):
        if not value(s,env):raise ValueError("failed base condition "+str(k)+": "+s)
    den,eligible,broken,sep=separate({k:str(v) for k,v in env.items()},set(),8)
    if broken or sep:raise ValueError("a mask condition failed")
    quad=env[q(0,0)]+env[q(1,1)]-2*env[q(0,1)]
    if quad>=0:raise ValueError("expected diagnostic negative square")
    return {"literal_graph_vertices":16,"mask_pivot_pairs_enumerated":524288,"feasible_pairs":eligible,"strict_rows_violated":broken,"all_base_conditions_verified":len(base),"common_denominator":str(den),"vector_e0_minus_e1_quadratic":str(quad),"full_global_linear_relaxation_satisfiable":True,"actual_H1_counterexample":False,"reason":"The symmetric matrix does not consist of products of the weights; it even has a negative quadratic direction."}
if __name__=="__main__":print(json.dumps(verify(json.load(open(sys.argv[1]))),indent=2))
