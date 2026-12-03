"""Exact finite necessary-condition search, not a Lean certificate.

For positive denominations, prefix decisions determine SSR of every prefix total.
We retain only branches with unique minimal multisets, next coin <= 2*previous,
at most two pairs with any positive difference, and the doubled-step obstruction.
The latter two are proved necessities of unbounded gaps in upstream reductions.
"""
import argparse, json, time
from collections import Counter

def allowed(coins, x):
    S=set(coins)
    dif=Counter(b-a for i,a in enumerate(coins) for b in coins[i+1:])
    for a in coins:
        d=x-a
        if dif[d]>=2:
            return False, ('third_difference', d)
        if d in S and 2*d in S and a>=2*d:
            return False, ('doubled_step',d)
    # Adding x can itself complete a doubled pair d,2d.
    if x%2==0 and x//2 in S:
        d=x//2
        if any(a>=x and a+d in S for a in coins):
            return False, ('new_doubled_step', d)
    return True, None

def minimal(coins, reps, n):
    best=n+1; found=set()
    for c in coins:
        if c>n: break
        R=tuple(sorted(reps[n-c]+(c,)))
        if len(R)<best: best=len(R);found={R}
        elif len(R)==best:found.add(R)
    return best,found

def run(k, r, horizon, budget, keep=3):
    B=2**k;A=B+r;pref=tuple(2**j for j in range(k+1))
    reps=[()]
    for n in range(1,A):
        _,rs=minimal(pref,reps,n)
        assert len(rs)==1
        reps.append(next(iter(rs)))
    ok,reason=allowed(pref,A)
    if not ok:return {'k':k,'r':r,'dead_at':A,'reason':reason,'nodes':0}
    coins=pref+(A,);reps.append((A,));stack=[(A+1,coins,reps)]
    maxn=A;nodes=0;survivors=[];st=time.monotonic();last_dead=None;deepest=None
    while stack and nodes<budget:
        n,coins,reps=stack.pop();nodes+=1
        if n>maxn: maxn=n;deepest={'n':n,'coins':coins}
        if n>horizon:
            survivors.append(coins)
            if len(survivors)>=keep:break
            continue
        best,rs=minimal(coins,reps,n)
        ok,reason=allowed(coins,n)
        if ok:stack.append((n+1,coins+(n,),reps+[(n,)]))
        if len(rs)==1 and n<2*coins[-1]:
            stack.append((n+1,coins,reps+[next(iter(rs))]))
        elif not ok:last_dead={'n':n,'coins':coins,'tie':list(rs)[:2],'reason':reason}
    return {'k':k,'r':r,'maxn':maxn,'nodes':nodes,'exhausted':not stack,'seconds':time.monotonic()-st,'survivors':survivors,'last_dead':last_dead,'deepest':deepest}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--k',type=int,default=5);p.add_argument('--r',type=int);p.add_argument('--horizon',type=int);p.add_argument('--budget',type=int,default=100000);p.add_argument('--keep',type=int,default=1);a=p.parse_args()
    for r in ([a.r] if a.r is not None else range(1,2**a.k)):
        print(json.dumps(run(a.k,r,a.horizon or 4*2**a.k,a.budget,a.keep)),flush=True)
