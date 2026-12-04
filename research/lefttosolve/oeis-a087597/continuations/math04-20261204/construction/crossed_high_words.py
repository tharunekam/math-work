"""High-block necessary equation for crossed A087597 transfers. No Lean invocation."""
from collections import defaultdict, deque
from fractions import Fraction
from itertools import product
import json
from math import floor, isqrt
from extension_check import adjacent_difference


def quotient_pairs(u,v,s,t):
    # Z/q < sqrt(8 * 4/5) < 3 for any positive root solution.
    cuts = {Fraction(j,n) for n in (u,v) for j in range(3*n+1)}
    cuts = sorted(cuts)
    probes = cuts[1:-1] + [(a+b)/2 for a,b in zip(cuts,cuts[1:])]
    return sorted({(floor(s*u*z),floor(t*v*z)) for z in probes})


def allowed_top(m0,d0,u,s):
    residues = {1,5,9}
    X, Y = (8*m0+1)%10, (8*d0+1)%10
    if X not in residues or Y not in residues:
        return ()
    return tuple(sorted({(s*u*z)%10 for z in (1,3,5,7,9)
                         if z*z%10 == X*Y%10 and s*u*z%10}))


def prefix_allowed(digits,u,v,s,t,k,ell):
    scale=10**len(digits)
    lead=int(digits)
    difference=adjacent_difference(lead)
    # Because the input starts with a nonzero digit, D on this prefix
    # gives the correct high padded difference digits, including initial zeros.
    lower=Fraction(64*lead*difference,scale*scale)
    upper=Fraction(64*(lead+1)*(difference+1),scale*scale)
    intervals=[(Fraction(h,n),Fraction(h+1,n)) for n,h in ((s*u,k),(t*v,ell))]
    lo=max([Fraction(0)]+[min(a,b) for a,b in intervals])
    hi=min([max(a,b) for a,b in intervals])
    return 0<hi and lo<=hi and lo*lo<upper and hi*hi>lower


def exact_survivor(m,u,v,s,t,k,ell):
    d=adjacent_difference(m)
    x,y=isqrt(8*m+1),isqrt(8*d+1)
    if x*x!=8*m+1 or y*y!=8*d+1: return False
    q=10**len(str(m))
    if s*u*x*y//q != k or t*v*x*y//q!=ell: return False
    xp,yp=4*u*q*y+s*x,4*v*q*x+t*y
    return 8*adjacent_difference((xp*xp-1)//8)+1==yp*yp


def high_language(u,v,s,t,k,ell):
    A, B = 16*u*u, 16*v*v
    C, E = 2*u*u+k, 2*v*v+ell
    parents = {}
    reverse=defaultdict(list)
    starts=defaultdict(set)
    todo = deque()
    # Handle the one-digit strings separately: D(m)=0.
    tiny = [m for m in range(1,10) if m in allowed_top(m,0,u,s)
            and C>0 and adjacent_difference(C)==B*m+E]
    for m0, m1 in product(range(10),repeat=2):
        d0=abs(m0-m1)
        tops=allowed_top(m0,d0,u,s)
        if not tops:
            continue
        carry,p0=divmod(A*d0+C,10)
        desired_carry,desired0=divmod(B*m0+E,10)
        state=(m1,p0,carry,desired0,desired_carry,tops)
        starts[state].add(m0)
        if state not in parents:
            parents[state]=m0
            todo.append(state)
    accepting=[]
    while todo:
        state=todo.popleft()
        m1,p0,carry,desired0,desired_carry,tops=state
        high,p1=divmod(carry,10)
        if m1 in tops and high>0 and abs(p0-p1)==desired0:
            if adjacent_difference(10*high+p1)==B*m1+desired_carry:
                accepting.append(state)
        new_desired_carry,desired1=divmod(B*m1+desired_carry,10)
        for m2 in range(10):
            new_carry,p1=divmod(A*abs(m1-m2)+carry,10)
            if abs(p0-p1)!=desired0:
                continue
            child=(m2,p1,new_carry,desired1,new_desired_carry,tops)
            reverse[child].append(state)
            if child not in parents:
                parents[child]=state
                todo.append(child)
    productive=set(accepting)
    queue=deque(accepting)
    while queue:
        cur=queue.popleft()
        for prev in reverse[cur]:
            if prev not in productive:
                productive.add(prev)
                queue.append(prev)
    # A topological sort detects a productive cycle; predecessor enumeration is
    # exhaustive only in the acyclic case.
    degree={c:len(reverse[c]) for c in productive}
    forward=defaultdict(list)
    for c in productive:
        for prev in reverse[c]:
            forward[prev].append(c)
    queue=deque(c for c,n in degree.items() if n==0)
    ordered=[]
    while queue:
        c=queue.popleft()
        ordered.append(c)
        for nxt in forward[c]:
            degree[nxt]-=1
            if not degree[nxt]: queue.append(nxt)
    cyclic=len(ordered)!=len(productive)
    examples=list(tiny)
    if not cyclic:
        def recover(c,digits):
            digits+=str(c[0])
            for m0 in starts[c]: examples.append(int(digits+str(m0)))
            for prev in reverse[c]: recover(prev,digits)
        for c in accepting: recover(c,'')
    else:
        for state in accepting:
            digits=''
            while not isinstance(state,int):
                digits+=str(state[0])
                state=parents[state]
            examples.append(int(digits+str(state)))
    real_survivors=[]
    exact_hits=[m for m in tiny if exact_survivor(m,u,v,s,t,k,ell)]
    def check_prefix(c,digits):
        digits+=str(c[0])
        if not prefix_allowed(digits,u,v,s,t,k,ell):
            return
        for m0 in starts[c]:
            m=int(digits+str(m0))
            if exact_survivor(m,u,v,s,t,k,ell): exact_hits.append(m)
        if len(digits)==7:
            if reverse[c]: real_survivors.append(digits)
            return
        for prev in reverse[c]: check_prefix(prev,digits)
    for c in accepting: check_prefix(c,'')
    return len(parents), len(accepting)+len(tiny), examples, cyclic, len(productive), real_survivors, exact_hits



def check(u,v):
    count=total=0
    rows=[]
    for s,t in product((-1,1),repeat=2):
        for k,ell in quotient_pairs(u,v,s,t):
            size,num,ew,cyclic,prod,prefix,hits=high_language(u,v,s,t,k,ell)
            count+=size
            total+=num
            if ew:
                rows.append(dict(s=s,t=t,k=k,ell=ell,productive_cycle=cyclic,productive_states=prod,words_or_cycle_examples=ew,unresolved_prefixes=prefix,exact_hits=hits))
    return dict(u=u,v=v,visited_states=count,accepting_states_or_tiny_words=total,examples=rows)


if __name__=='__main__':
    import sys
    pairs=[tuple(map(int,arg.split(','))) for arg in sys.argv[1:]]
    print(json.dumps([check(u,v) for u,v in pairs],indent=2))
