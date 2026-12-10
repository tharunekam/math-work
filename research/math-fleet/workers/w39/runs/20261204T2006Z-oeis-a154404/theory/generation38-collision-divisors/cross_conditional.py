"""Independent weighted-fiber replay; reuses earlier complete inventory and primitive parts."""
from collections import defaultdict,Counter
from fractions import Fraction as Q
from math import gcd,lcm
import json
import verify_conditional as main
import run_table as c
from collision_profile import fib

N=0;E=0;B=0;K=0
orig_group=main.group_max;orig_exact=main.exact;orig_profile=main.conditional_profiles;orig_cap=c.capacity

def bound(P,coords,weights):
    global B
    W=sum(weights);D=main.D;groups=defaultdict(lambda:defaultdict(int))
    for (m,a),w in zip(coords,weights):
        if not w:continue
        g=gcd(m,P);q=P//g;h=gcd(q,D)
        if g==P or P%4==0 and g==P//2 or P%8==4 and g==P//4:continue
        # Projection of one input fiber onto the gcd coordinate: one class modulo h.
        groups[g][(a*(m//g))%h]+=w
    masses={g:Q(c.phi[gcd(P//g,D)]*max(vals.values()),W*c.phi[P//g]) for g,vals in groups.items()}
    O=E0=Q(0)
    for g,v in masses.items():
        if g%2:O=max(O,v*min(2,c.phi[P//g]));continue
        if P%4:E0=max(E0,v);continue
        j=(g&-g).bit_length()-1;b=(P&-P).bit_length()-1
        h=2*g if j==b-1 else g//2 if j==b else g
        E0=max(E0,v*min(2,c.phi[P//g]) if g==h else v+masses.get(h,0))
    ans=O+E0;assert ans==orig_group(P,coords,weights);B+=1;return ans

def exact(P,p,coords,weights):
    global E
    W=sum(weights);D=main.D;hist=defaultdict(int);den=c.phi[P]
    for (m,a),w in zip(coords,weights):
        if not w:continue
        q=P//gcd(P,m);h=gcd(q,D);count=c.phi[q]//c.phi[h]
        for u in range(a%h,q,h):
            if gcd(u,q)==1:hist[fib(m*u%P)[0]%p]+=w*(den//count)
    assert sum(hist.values())==W*den
    v=Q(max(0,max((x for r,x in hist.items() if r),default=0)-hist[0]),W*den);assert v==orig_exact(P,p,coords,weights);E+=1;return v

def profile(P,coords,D,R):
    global N
    den,parts=orig_profile(P,coords,D,R);weights=main.WEIGHTS;W=sum(weights);L=lcm(P,D)
    raw=defaultdict(int)
    for (m,a),w in zip(coords,weights):
        units=[u for u in range(a,L,D) if gcd(u,L)==1]
        if w:
            for u in units:raw[m*u%P]+=w*(den//len(units))
    vals=[0,1]
    for i in range(2,P):vals.append((vals[-2]+vals[-1])%R)
    groups=[[],[]];seen=set()
    for s,v in sorted(raw.items()):
        if s in seen or vals[s]==0:continue
        assert gcd(vals[s],R)==1
        t=(-s)%P if s%2 else (P//2-s)%P if P%4==0 else s
        assert vals[s]==vals[t]
        groups[s%2].append((s,v+(raw.get(t,0) if s!=t else 0)));seen.update((s,t))
    base=max((v for grp in groups for s,v in grp),default=0);prod=defaultdict(lambda:1)
    for s,v in groups[0]:
        for t,w in groups[1]:
            if v+w>base:prod[v+w]=prod[v+w]*(vals[s]-vals[t])%R
    rem=R;want={}
    for v,d in sorted(prod.items(),reverse=True):
        old=rem
        while (g:=gcd(rem,d))>1:rem//=g
        if old!=rem:want[Q(v,W*den)]=old//rem
    if rem>1:want[Q(base,W*den)]=rem
    got=defaultdict(lambda:1)
    for r,vs in parts:got[Q(max(sum(a*b for a,b in zip(v,weights)) for v in vs),den*W)]*=r
    assert got==want,(P,got,want);N+=1;return den,parts

def cap(P,R,T):
    global K
    a=T+1+((1-(T+1))%P);b=T+1+((P//2-1-(T+1))%P);prod=1;k=0
    while True:
        if P%4 or a<b:
            v=a;a+=P
            if v%5 not in (1,4):continue
        else:
            v=b;b+=P
            if v%5 not in (2,3):continue
        if prod*v>R:break
        prod*=v;k+=1
    assert k==orig_cap(P,R,T);K+=1;return k

if __name__=='__main__':
    main.group_max=bound;main.exact=exact;main.conditional_profiles=profile;c.capacity=cap
    result=main.verify(main.COORDS,main.WEIGHTS)
    # Convert tuples to the JSON shape before comparing.
    assert json.loads(json.dumps(result))==json.load(open('conditional-result.json'))
    print('Exact replay agrees:',len(result['table']),'rows;',B,'period bounds;',E,'prime histograms;',N,'cofactor partitions;',K,'capacities')
