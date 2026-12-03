"""Test whether the first binary defect A=B+r bounds every later gap by r.

Only unique SSR is enforced. No ratio, density or forbidden-difference test is
used. Branches with an already forced infinite progression of step <=r can be
safely absorbed for this specific conjecture, using upstream pair_forces.
"""
from search import minimal
import argparse,json,time

def forced_small_progression(C,r):
    S=set(C)
    for d in C:
        if d>r:break
        if 2*d in S:
            for x in C:
                if x>=2*d and x+d in S:return d,x
    return None

def run(k,r,horizon=500,budget=1000000):
    B=2**k;A=B+r;C=tuple(2**j for j in range(k+1))+(A,)
    R=[()]
    for n in range(1,A+1):
        _,rs=minimal([c for c in C if c<=n],R,n)
        assert len(rs)==1
        R.append(next(iter(rs)))
    stack=[(A+1,C,R)];nodes=0;absorbed=0;boundary=0;maxn=0;st=time.monotonic()
    while stack and nodes<budget:
        n,C,R=stack.pop();nodes+=1;maxn=max(maxn,n)
        if forced_small_progression(C,r):absorbed+=1;continue
        if n>horizon:boundary+=1;continue
        _,rs=minimal(C,R,n)
        if len(rs)==1 and n>=C[-1]+r:
            return {'k':k,'r':r,'nodes':nodes,'counter_coins':C,'unique_through':n,'gap_at_least':n-C[-1]+1,'seconds':time.monotonic()-st}
        stack.append((n+1,C+(n,),R+[(n,)]))
        if len(rs)==1:stack.append((n+1,C,R+[next(iter(rs))]))
    return {'k':k,'r':r,'nodes':nodes,'absorbed':absorbed,'boundary':boundary,'pending':len(stack),'maxn':maxn,'seconds':time.monotonic()-st}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--k',type=int,default=3);p.add_argument('--r',type=int);p.add_argument('--horizon',type=int,default=500);p.add_argument('--budget',type=int,default=1000000);a=p.parse_args()
    for r in ([a.r] if a.r else range(1,2**a.k)):
        print(json.dumps(run(a.k,r,a.horizon,a.budget)),flush=True)
