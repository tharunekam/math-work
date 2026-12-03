"""Test Muirhead certificates after translating the minimum variable.

Let F_n be the original rational polynomial, D=n(2n-2). This file computes
the exact coefficients of 2^n*n^(2n-2)*F_n(z,z+u1,...,z+u_(n-1)), grouped
by powers of z and by symmetric monomial shapes in the u variables.
Each homogeneous coefficient is tested for membership in the cone generated
by nonnegative monomials and Muirhead differences.
"""
from collections import Counter
from functools import lru_cache
from math import comb,factorial
import argparse,json,time
from transport import partitions,dominates,Dinic


def binom(a,b):
    return comb(a,b) if 0<=b<=a else 0


@lru_cache(None)
def lhs_terms(n,b):
    return tuple(binom(n*k,b) for k in range(2*n-1))


def coefficient(n,shape):
    m=2*n-2
    dp=[0]*(m+1)
    dp[0]=1
    for b in shape:
        factors=lhs_terms(n,b)
        ndp=[0]*(m+1)
        for t,value in enumerate(dp):
            if not value:continue
            for k in range(m-t+1):
                if factors[k]:
                    ndp[t+k]+=value*comb(m-t,k)*factors[k]
        dp=ndp
    lhs=sum(dp)
    rhs=0
    for s in range(n):
        low=2*(n-1-s)
        # The first variable has no u part and belongs to S or S-complement.
        dp=[1,1]+[0]*(n-1)
        for b in shape:
            a,c=binom(low,b),binom(low+2*n,b)
            dp=[a*dp[j]+(c*dp[j-1] if j else 0) for j in range(n+1)]
        rhs+=(2 if s==0 else 1)*dp[s]
    return 2**n*lhs-n**m*rhs


def degree_audit(n,d,detail=False,certificate=False):
    shapes=[]
    weights=[]
    nv=n-1
    for small in partitions(d,length=nv):
        shape=small+(0,)*(nv-len(small))
        count=factorial(nv)
        for freq in Counter(shape).values():count//=factorial(freq)
        c=coefficient(n,shape)
        if c:
            shapes.append(shape)
            weights.append(c*count)
    positive=[(a,c) for a,c in zip(shapes,weights) if c>0]
    negative=[(a,-c) for a,c in zip(shapes,weights) if c<0]
    demand=sum(c for _,c in negative)
    result={'n':n,'u_degree':d,'z_degree':n*(2*n-2)-d,
            'shapes':len(shapes),'negative_shapes':len(negative),
            'sum_coefficients':sum(weights),'feasible':True}
    if not negative:return result
    nr,np=len(negative),len(positive)
    src,sink=nr+np,nr+np+1
    flow=Dinic(sink+1)
    for i,(a,c) in enumerate(negative):flow.add(src,i,c)
    for j,(a,c) in enumerate(positive):
        flow.add(nr+j,sink,c)
        for i,(b,_) in enumerate(negative):
            if dominates(a,b):flow.add(i,nr+j,demand)
    got=flow.flow(src,sink,demand)
    result['feasible']=got==demand
    result['deficit']=demand-got
    if got<demand or detail:
        reached=flow.reachable(src)
        result['negative_coefficients']=[{'shape':a,'normalized_weight':c} for a,c in negative]
        result['hall_negative_shapes']=[a for i,(a,_) in enumerate(negative) if i in reached]
    if certificate:
        transfers=[]
        used=[0]*np
        for i,(to_shape,_) in enumerate(negative):
            for j,remaining,rev in flow.g[i]:
                if nr<=j<nr+np:
                    amount=flow.g[j][rev][1]
                    if amount:
                        from_shape=positive[j-nr][0]
                        assert dominates(from_shape,to_shape)
                        transfers.append({'donor':from_shape,'recipient':to_shape,'weight':amount})
                        used[j-nr]+=amount
        leftover=[{'shape':a,'weight':c-used[j]} for j,(a,c) in enumerate(positive) if c>used[j]]
        result['transfers']=transfers
        result['leftover_nonnegative_means']=leftover
        assert all(c>=used[j] for j,(_,c) in enumerate(positive))
        assert sum(t['weight'] for t in transfers)==got
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int,nargs='+')
    p.add_argument('--degree',type=int,nargs='+')
    p.add_argument('--failures-only',action='store_true')
    p.add_argument('--detail',action='store_true')
    p.add_argument('--certificate',action='store_true')
    args=p.parse_args()
    for n in args.n:
        started=time.monotonic()
        counts={'degrees':0,'feasible':0,'with_negative':0}
        for d in args.degree if args.degree else range(n*(2*n-2)+1):
            result=degree_audit(n,d,args.detail,args.certificate)
            counts['degrees']+=1
            counts['feasible']+=int(result['feasible'])
            counts['with_negative']+=int(result['negative_shapes']>0)
            if not args.failures_only or not result['feasible']:
                print(json.dumps(result),flush=True)
        print(json.dumps({'summary':n,**counts,'seconds':time.monotonic()-started}),flush=True)
