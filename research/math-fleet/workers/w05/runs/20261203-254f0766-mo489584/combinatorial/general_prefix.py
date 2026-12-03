"""Necessary-condition DFS for an arbitrary fixed non-dissociated prefix.
No growth bound. Used only to test the broader dissociation bridge.
"""
from search import minimal,allowed
import argparse,json,time

def run(c,horizon,budget):
    C=(1,c,c+1);R=[()]
    for n in range(1,c+2):
        _,rr=minimal(tuple(a for a in C if a<=n),R,n)
        assert len(rr)==1
        R.append(next(iter(rr)))
    stack=[(c+2,C,R)];nodes=0;mx=c+1;deepest=None;t=time.monotonic()
    while stack and nodes<budget:
        n,C,R=stack.pop();nodes+=1
        if n>mx:mx=n;deepest=C
        if n>horizon:return {'c':c,'nodes':nodes,'surviving_prefix':C,'horizon':horizon,'seconds':time.monotonic()-t}
        _,rr=minimal(C,R,n)
        ok,reason=allowed(C,n)
        if ok:stack.append((n+1,C+(n,),R+[(n,)]))
        if len(rr)==1:stack.append((n+1,C,R+[next(iter(rr))]))
    return {'c':c,'nodes':nodes,'maxn':mx,'pending':len(stack),'deepest':deepest,'seconds':time.monotonic()-t}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--c',type=int,default=5);p.add_argument('--horizon',type=int,default=250);p.add_argument('--budget',type=int,default=100000);a=p.parse_args()
    print(json.dumps(run(a.c,a.horizon,a.budget)))
