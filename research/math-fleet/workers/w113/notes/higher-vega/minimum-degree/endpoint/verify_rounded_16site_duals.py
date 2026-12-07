"""Certify the rounded 16-site projection using rational linear combinations.

Default replay needs only Python's standard library. --discover optionally
regenerates the multipliers using scipy; every result is checked exactly.
"""
from fractions import Fraction as F
from itertools import product
from hashlib import sha256
import json
from pathlib import Path
import sys

N=12
class V(tuple):
    def __add__(self,o):
        o=vec(o); return V(x+y for x,y in zip(self,o))
    __radd__=__add__
    def __neg__(self):return V(-x for x in self)
    def __sub__(self,o):return self+-vec(o)
    def __rsub__(self,o):return vec(o)+-self
    def __mul__(self,n):return V(x*n for x in self)
    __rmul__=__mul__
    def __truediv__(self,n):return self*F(1,n)

def vec(x):
    if isinstance(x,V):return x
    return V([F(0)]*N+[F(x)])
def var(i):return V(F(j==i) for j in range(N+1))

H,T,u,v,a,b,c,d,w4,w5,m,w7=map(var,range(N))
outer=F(10,3)
core=F(17,6)
D=2*H-2*T
J=u+v
R=[w4+w5,m+w7]
C=[w4+m,w5+w7]

def equal(x):return [x,-x]
def minimum(x,y,take_x):
    return (x,[y-x]) if take_x else (y,[x-y])

def strata():
    # Normalize the residue fraction r/n to one;
    # H is (1/6) divided by r/n. The outer, core degree losses differ.
    base=[H,T,u,v,a,b,c,d,w4,w5,m,w7, H/2-u,H/2-v,
          J-D+2*outer-a-b,D+2*core-c-d,b+d-v+core,a+c-u+core,
          R[0]-(T+D-J+b)+outer,R[1]-(T+D-J+a)+outer,
          C[0]-(T-u+d)+core,C[1]-(T-v+c)+core,
          *equal(w4+w5+m+w7-(2*H-J)),c-d]
    nonisol=[T-a,T-b,T+D-v-c,T+D-u-d]
    actual=nonisol+[w4,w5,m,w7,a,u,v,b,u,v,c,d]
    for symmetric,mode in product([False,True],['m0','w50','both']):
        large=mode=='both'
        rows=base.copy()
        if symmetric:
            U=W=(u+v)/2;rows.extend([core-u+v,core+u-v])
        else:
            U,W=u,v;rows.extend(equal(d));rows.append(u-v)
        if large:
            rows.extend([a+d-v+core,b+c-u+core])
        else:rows.extend(equal(m if mode=='m0' else w5))
        choose=2 if symmetric and not large else (1 if symmetric or not large else 0)
        for bits in product([False,True],repeat=choose+(1 if large else 0)):
            rr=rows.copy()
            if symmetric and large:
                ci,conds=minimum((c+d)/2,U,bits[0]);di=ci;rr+=conds
            elif symmetric:
                ci,conds=minimum(c,U,bits[0]);rr+=conds
                di,conds=minimum(d,U,bits[1]);rr+=conds
            elif large:ci,di=U-W,vec(0)
            else:
                ci,conds=minimum(c,U,bits[0]);rr+=conds;di=vec(0)
            if large:
                cap=H-U if symmetric else H-(3*U-W)/2
                mm,conds=minimum(m,cap,bits[-1]);rr+=conds
            else:mm=vec(0)
            tt=H-(ci+di)/2
            A,B=U-ci,W-di
            P,Q=tt-A,tt-B
            ideal=[P,Q,Q,P,tt-U+di-mm,ci-di+mm,mm,Q-mm,A,U,W,B,U,W,ci,di]
            guards=[*ideal,U-W,ci-di,U-ci,W-di,
                    (2*H-(2*U+ci-di) if symmetric else 2*H-(2*U+ci))]
            if large:guards.append((H-U-mm) if symmetric else (H-(3*U-W)/2-mm))
            maxerr=[42,42,41,41,58,65,16,63,23,1,1,23,1,1,17,17]
            targets={f'host-nonnegative-{i}':expr for i,expr in enumerate(guards)}
            for i,(p,q,h) in enumerate(zip(actual,ideal,maxerr)):
                targets[f'distance-{i}-positive']=4*h-(p-q)
                targets[f'distance-{i}-negative']=4*h+(p-q)
            yield f'{int(symmetric)}-{mode}-'+''.join(str(int(x)) for x in bits),rr,targets


def proof(target,rows):
    import numpy as np
    from scipy.optimize import linprog
    # A cone proof with all nonconstant residual coordinates identically zero.
    # A nonnegative constant remainder is checked in exact arithmetic below.
    A=np.array([[float(v[i]) for v in rows] for i in range(N)])
    obj=np.array([float(v[-1]) for v in rows])
    sol=linprog(obj,A_eq=A,b_eq=np.array(list(map(float,target[:-1]))),bounds=(0,None),method='highs')
    if not sol.success or sol.fun>float(target[-1])+1e-7:
        # An inconsistent branch has Farkas evidence for -1 and proves all claims.
        out=linprog(np.ones(len(rows)),A_ub=[obj],b_ub=[-1],A_eq=A,b_eq=[0]*N,bounds=(0,None),method='highs')
        if not out.success:raise ValueError((sol.message,sol.fun,target[-1]))
        return ['empty',[(i,str(F(float(z)).limit_denominator(100000))) for i,z in enumerate(out.x) if z>1e-9]]
    return [(i,str(F(float(z)).limit_denominator(100000))) for i,z in enumerate(sol.x) if z>1e-9]


def verify(p,target,rows):
    if p and p[0]=='empty':
        return verify(p[1],vec(-1),rows)
    s=vec(0)
    for i,n in p:
        assert type(i)==int and 0<=i<len(rows) and F(n)>0
        s+=rows[i]*F(n)
    assert s[:-1]==target[:-1] and s[-1]<=target[-1],(target,s)


def run(discover):
    f=Path(__file__).with_name('rounded-16site-duals.json')
    allproofs={} if discover else json.loads(f.read_text())
    checked=0; branches=0; l1=F(0); branch_bounds={}
    for k,rows,targets in strata():
        if discover:
            p={}
            for name,t in targets.items():
                try: p[name]=proof(t,rows)
                except ValueError as exc:raise ValueError((k,name,exc)) from exc
                if p[name] and p[name][0]=='empty':
                    p={'infeasible':p[name]};break
            allproofs[k]=p
        p=allproofs[k]
        if 'infeasible' in p:
            assert set(p)=={'infeasible'};verify(p['infeasible'],vec(-1),rows)
        else:
            assert set(p)==set(targets)
            for name,t in targets.items():verify(p[name],t,rows);checked+=1
            signed=[]
            for i in range(16):
                costs=[]
                for sign in ('positive','negative'):
                    name=f'distance-{i}-{sign}'
                    constant=sum((rows[j][-1]*F(q) for j,q in p[name]),F(0))
                    costs.append(max(F(0),constant))
                signed.append(costs)
            # Exact zero-sum changes: test every possible positive-sign subset.
            # For fixed positive capacity retain the minimum removed negative capacity.
            dp={F(0):F(0)}
            for a,b in signed:
                prior=dp.copy()
                for pos,neg in prior.items():
                    nxt=pos+a
                    dp[nxt]=min(dp.get(nxt,neg+b),neg+b)
            total_neg=sum((b for a,b in signed),F(0))
            bound=2*max(min(s,total_neg-wasted) for s,wasted in dp.items())
            branch_bounds[k]=str(bound)
            l1=max(l1,bound)
        branches+=1
    assert branches==len(allproofs)
    if discover:f.write_text(json.dumps(allproofs,sort_keys=True,separators=(',',':'))+'\n')
    return {'piecewise_rounded_cases':branches,'nonnegative_target_certificates':checked,
            'outer_degree_loss_per_r_over_n':str(outer),'core_degree_loss_per_r_over_n':str(core),
            'distance_L1_per_r_over_n':str(l1),'support_case_distance_bounds':branch_bounds,
            'source_sha256':sha256(f.read_bytes()).hexdigest()}

if __name__=='__main__':print(json.dumps(run('--discover' in sys.argv),sort_keys=True,indent=2))
