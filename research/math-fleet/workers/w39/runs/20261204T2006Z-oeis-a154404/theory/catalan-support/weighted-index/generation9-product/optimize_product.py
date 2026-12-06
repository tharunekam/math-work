#!/usr/bin/env python3
"""Search for mixed-parity prime-product obstruction using a knapsack dual.
Round the weights and dual coefficient; audit_product.py checks exact inequalities.
"""
from optimize import *

def cost(p):return (p**100).bit_length()-1

def solve_product(B,D,L,bits,target):
    known,unknown=inventory(D,L); m=Model(B)
    for i in range(B):
        if ((i%3!=0)!=bool(target)):m.obj[i]=-2
    lam=m.var(bits)
    def item(y,mult,c):
        u=m.var(mult);m.add_ub({y:1,lam:-c/100,u:-1})
    for p,P in known:
        g=math.gcd(B,P);ms=m.marginal(g);y=m.var();f=g/P
        for bucket in buckets(p,P):
            d={k:n*f for k,n in Counter(ms[i%g] for i in bucket).items()};d[y]=-1;m.add_ub(d)
        item(y,1,cost(p))
    for P,u in unknown:
        e,o=m.period_bound(P);y=m.var();m.add_ub({e:1,o:1,y:-1});item(y,u,cost(L+1))
    # For odd prime p != 5, period divides p-1 (split) or 2(p+1)
    # (nonsplit), so p >= P/2-1. All later members of a type have
    # smaller hit bound and larger cost. No positive excess in this tail.
    for P in tail_periods(B,D):
        e,o=m.period_bound(P);m.add_ub({e:1,o:1,lam:-cost(P//2-1)/100})
    print('LP',B,D,L,bits,target,'known',len(known),'unknown',sum(u for _,u in unknown),'vars',len(m.obj),'ub',len(m.ub),'eq',len(m.eq),flush=True)
    A,b=m.mat(m.ub); E,f=m.mat(m.eq)
    sol=linprog(m.obj,A_ub=A,b_ub=b,A_eq=E,b_eq=f,bounds=m.bounds,method='highs',options={'time_limit':90})
    if sol.x is None:print('FAIL',sol.message,flush=True);return None
    w=np.rint(sol.x[:B]*10**10).astype(np.int64).tolist()
    opp=sum(w[i] for i in range(B) if ((i%3!=0)!=bool(target)))/sum(w)
    # round lambda upward to preserve tail dominance despite integer rounding
    dual=math.ceil(sol.x[lam]*10**10)+100
    print('RESULT',sol.status,sol.message,'objective minus 1',sol.fun-1,'opposite mass',opp,'lambda',dual,'weights nonzero',sum(x!=0 for x in w),flush=True)
    out={'B':B,'D':D,'L':L,'bits':bits,'target_parity':target,'weights':w,'lambda_num':dual,'lambda_den':10**10,'cost_scale':100,'solver_objective_minus_1':float(sol.fun-1),'solver_status':sol.status}
    with open(f'product-{B}-{bits}-{target}.json','w') as h:json.dump(out,h,separators=(',',':'))
    return out
if __name__=='__main__':solve_product(*map(int,sys.argv[1:]))
