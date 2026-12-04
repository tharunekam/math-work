#!/usr/bin/env python3
"""Replay every initial global moment inequality and scan every eligible mask on two rational assignments."""
import json,re,sys
from fractions import Fraction as F
from global_linear_moments import initial,separate,q
from lazy_global_residual import V
a=[5,15,201,15,15,98,201,15,35,35,30,128,221,216,5,5]
w=[F(t,1240) for t in a]
def value(s,env):
    ts=iter(re.findall(r'\(|\)|[^\s()]+',s))
    def expr(t):
        if t!='(':return env[t] if t in env else F(t)
        op=next(ts);xs=[]
        for y in ts:
            if y==')':break
            xs.append(expr(y))
        if op=="assert":return xs[0]
        if op=="+":return sum(xs)
        if op=="*":
            v=F(1)
            for x in xs:v*=x
            return v
        if op=="and":return all(xs)
        if op=="or":return any(xs)
        a,b=xs
        return {"=":a==b,">":a>b,"<":a<b,"<=":a<=b,">=":a>=b}[op]
    v=expr(next(ts))
    if next(ts,None) is not None: raise ValueError("extra tokens")
    return v
def main():
    assert sum(w)==1
    rows=[x for x in initial() if x.startswith("(assert ")]
    out={"method":"explicit rational models of the initial necessary constraints only","normalization":1240,"weight_numerators":a,"rows":len(rows),"models":[],"target_verified":False}
    for eps in [F(0),F(1,12400)]:
        shift=[eps,-eps]+[F(0)]*14
        # Mixture of outer products for w+shift and w-shift.
        num={**{f"w{i}":w[i] for i in V},**{q(i,j):w[i]*w[j]+shift[i]*shift[j] for i in V for j in V[i:]}}
        for k,r in enumerate(rows):
            if not value(r,num):raise ValueError(f"row {k} failed: {r}")
        assign={k:str(v) for k,v in num.items()}
        den,eligible,broken,masks=separate(assign,set(),8)
        if not broken:raise ValueError("expected explicit ordinary sparse witness")
        out["models"].append({"shift_e0_minus_e1":str(eps),"rank_one":not eps,"rows_verified":len(rows),"common_denominator":str(den),"all_mask_pivot_pairs":524288,"feasible_pairs":eligible,"violated_no_sparse_or_pair_rows":broken,"separators":[{"I":I,"j":j,"Q":str(F(x,den)),"Qcomp":str(F(y,den))} for score,I,j,x,y in masks]})
    print(json.dumps(out,indent=2))
if __name__=="__main__":main()
