"""Test proposed monotone next-tie slack after a nondissociated prefix."""
from itertools import combinations
from search import minimal
import json

def first_tie(C,limit):
    reps=[()]
    for n in range(1,limit+1):
        _,rs=minimal(C,reps,n)
        if len(rs)>1:return n,list(rs)
        reps.append(next(iter(rs)))
    return None,None

def nondissoc(C):
    sums={0}
    for c in C:
        new={n+c for n in sums}
        if new&sums:return True
        sums|=new
    return False

if __name__=='__main__':
    tested=0
    for M in range(3,19):
        for size in range(3,min(6,M)+1):
            for middle in combinations(range(2,M),size-2):
                C=(1,)+middle+(M,)
                if not nondissoc(C):continue
                t,reps=first_tie(C,5*M*M)
                if t is None:continue
                # Only prefix-consistent systems matter.
                if t<=M:continue
                for added in range(M+1,t+1):
                    u,rr=first_tie(C+(added,),added+t-M+1)
                    tested+=1
                    if u is None or u-added>t-M:
                        print(json.dumps({'counter':C,'old_tie':t,'old_reps':reps,'added':added,'new_tie':u,'new_reps':rr,'tested':tested}),flush=True)
                        raise SystemExit
        print(json.dumps({'M':M,'tested':tested}),flush=True)
