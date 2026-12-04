"""Independent pair-local boolean-attainment DFA for first-run LCA constraints."""
from collections import deque
from first_run_lca import PAIRS,FirstRun
import json
X=(2,3,4,3,2);Y=(1,1,1,1);K=4;LIM=13
def pair_step(a,s,g):
    r,good=divmod(a,4);sidebit=1<<s
    if r==0 and s==1:return
    nr=r+int(r==0 or (r-1)%2!=s)
    if nr>LIM:return
    n=max(0,(r+1-s)//2 -1)
    goal=6-s
    if 0<n<goal:
        cap=(X,Y)[s][n-1]
        if g>cap:return
        if g==cap:good|=sidebit
        if nr>r: 
            if not good&sidebit:return
            good-=sidebit
    return 4*nr+good
def explore():
    # Densely minimize the two-owner automaton, retaining a named rejecting state.
    alphabet=[(s,g) for s in range(2) for g in range(1,K+1)]
    pairset={0};q=deque([0])
    while q:
        a=q.popleft()
        for s,g in alphabet:
            b=pair_step(a,s,g)
            if b is not None and b not in pairset:pairset.add(b);q.append(b)
    assert all(a//4!=LIM or a==LIM*4 for a in pairset)
    vals=sorted(pairset)+[None]
    groups={v:int(v==4*LIM) for v in vals}
    while True:
        sig=lambda a: (groups[a],*(groups[None if a is None else pair_step(a,s,g)] for s,g in alphabet))
        unique={};ref={}
        for a in vals:ref[a]=unique.setdefault(sig(a),len(unique))
        if len(set(ref.values()))==len(set(groups.values())):break
        groups=ref
    gs=sorted(set(groups.values()));reps={i:next(a for a in vals if groups[a]==i) for i in gs}
    bad=groups[None];finish=groups[LIM*4];start=groups[0]
    table=[[groups[None if reps[i] is None else pair_step(reps[i],s,g)] for s,g in alphabet] for i in gs]
    def step(z,o,g):
        s=list(z)
        for i,(a,b) in enumerate(PAIRS):
            if o==a or o==b:
                s[i]=table[z[i]][(o==b)*K+g-1]
                if s[i]==bad:return
        return tuple(s)
    init=(start,)*3;reachable={init};q=deque([init]);edges=0
    while q:
        z=q.popleft()
        for o in range(3):
            for g in range(1,K+1):
                s=step(z,o,g)
                if s is not None:
                    edges+=1
                    if s not in reachable:q.append(s);reachable.add(s)
    assert (finish,)*3 not in reachable
    return locals()
if __name__=='__main__':
    c=explore()
    print({k:len(c[k]) for k in ('pairset','gs','reachable')},'edges',c['edges'])
