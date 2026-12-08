"""Complete mixed palettes, and exact four-word repeated-collision factors."""
from math import gcd,isqrt,prod
from itertools import product,combinations
from collections import defaultdict,Counter
import json

def mul(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def sub(a,b): return a[0]-b[0],a[1]-b[1]
def cj(a): return a[0],-a[1]
def N(a): return a[0]*a[0]+a[1]*a[1]
def gp(xs):
    r=(1,0)
    for a in xs:r=mul(r,a)
    return r

def div(a,b):
    x,y=mul(a,cj(b)); k=N(b); assert x%k==y%k==0
    return x//k,y//k

def split(p):
    assert p>2 and all(p%d for d in range(2,isqrt(p)+1))
    for x in range(1,isqrt(p)+1):
        y=isqrt(p-x*x)
        if y>0 and x*x+y*y==p:return x,y
    raise ValueError(p)

def coord(fs,t,u):return mul(gp(cj(g) if p in t else g for p,g in fs.items()),u)
def ann(T):
    R=isqrt(T)
    return [(x,y) for x in range(-R,R+1) for y in range(-R,R+1) if T<=2*(x*x+y*y)<=2*T]

def audit(fs,A,B):
    n=len(A); assert len(B)==n and len({r[0] for r in A+B})==2*n
    pal=set(); seen=defaultdict(list); stat=Counter(); ex={}; maxfiber=1; minK=n
    for i,(a,s,u) in enumerate(A):
        row=defaultdict(list)
        for j,(b,t,v) in enumerate(B):
            d=N(sub(a,b)); row[d].append(j); pal.add(d)
        minK=min(minK,len(row)); maxfiber=max(maxfiber,max(map(len,row.values())))
        for ids in row.values():
            for j,k in combinations(ids,2):
                stat['pin_collision_incidence']+=1
                b,t,v=B[j]; c,t1,v1=B[k]
                for i1 in seen[j,k]:
                    a1,s1,u1=A[i1]; x0=sub(a,a1); y0=sub(b,c)
                    assert sum(x*y for x,y in zip(x0,y0))==0
                    groups={k:[] for k in 'GWYZH'}
                    for p in fs:
                        x=(p in s)!=(p in s1); y=(p in t)!=(p in t1)
                        k0='H' if x and y else 'Y' if x else 'Z' if y else 'W' if (p in s)!=(p in t) else 'G'
                        groups[k0].append(p)
                    G,W,Y,Z,H=(prod(groups[k0]) for k0 in 'GWYZH')
                    gamma=gp(cj(fs[p]) if p in s else fs[p] for p in groups['G'])
                    w=gp(cj(fs[p]) if p in t else fs[p] for p in groups['W'])
                    delta=gp(cj(fs[p]) if p in s else fs[p] for p in groups['Z'])
                    beta=gp(cj(fs[p]) if p in t else fs[p] for p in groups['Y'])
                    x=div(x0,gp([gamma,cj(w),delta])); y=div(y0,gp([gamma,w,beta]))
                    g=gp([cj(w),cj(w),delta,cj(beta)]); div(mul(cj(x),y),g)
                    NN=N(x)*N(y); assert NN%(W*W*Y*Z*H*H)==0
                    assert W*W<=4*(N(u)+N(u1))*(N(v)+N(v1))
                    if s==s1:assert W*W<=2*N(sub(u,u1))*(N(v)+N(v1))
                    stat['repeats']+=1; stat['different_pin_words']+=s!=s1; stat['different_B_words']+=t!=t1
                    stat['H_gt_1']+=H>1;stat['W_and_H']+=W>1 and H>1;stat['Y_gt_1']+=Y>1;stat['Z_gt_1']+=Z>1
                    for p in groups['H']:
                        assert NN%(p*p)==0;stat['H_prime_checks']+=1
                        # full means both factors at p divide actual coordinate.
                        # Record each of the four logical cases, with multiplicity.
                        c1=(a[0]%p==a[1]%p==0); c2=(a1[0]%p==a1[1]%p==0)
                        b1=(b[0]%p==b[1]%p==0); b2=(c[0]%p==c[1]%p==0)
                        if (p in s)!=(p in t):b1,b2=b2,b1
                        cases=[c1 and c2,c1 and b1,c2 and b2,b1 and b2];assert any(cases)
                        for k0,yes in enumerate(cases):stat['H_case_'+str(k0+1)]+=yes
                    if W>1 and H>1 and 'W_and_H' not in ex:ex['W_and_H']={'A':[a,a1],'B':[b,c],'words':[sorted(s),sorted(s1),sorted(t),sorted(t1)],'products':[G,W,Y,Z,H],'norm_product':NN}
                seen[j,k].append(i)
    return dict(n=n,pairs=n*n,K=len(pal),gcd=gcd(*pal),min_pin_K=minK,max_fiber=maxfiber,A_words=len({r[1] for r in A}),B_words=len({r[1] for r in B}),stats=dict(stat),example=ex)

def compact(ps,T,mode):
    fs={p:split(p) for p in ps}; words=[frozenset(p for j,p in enumerate(ps) if (i>>j)&1) for i in range(1<<len(ps))]
    R=isqrt(T); reps={}
    for t in words:
        for x in range(-R,R+1):
            for y in range(-R,R+1):
                u=x,y
                if not 0<N(u)<=T:continue
                a=coord(fs,t,u); rec=a,t,u
                # Different deterministic overlap representations, same coordinates.
                if a not in reps or mode==1 or (mode==2 and (sum(a)+len(t))%3==0):reps[a]=rec
    A=[]; B=[]
    for a,t,u in sorted(reps.values()):
        (B if a[0]>0 or a[0]==0 and a[1]>0 else A).append((a,t,u))
    r=audit(fs,A,B);r.update(ps=ps,T=T,mode=mode)
    return r

def high(p1,p2,blocks):
    ps=[p1,p2]+[p for block in blocks for p in block];fs={p:split(p) for p in ps}; W=p1*p2;Q=prod(ps[2:]);T=W//8
    us=[]; types=[]
    for p,other in [(p1,p2),(p2,p1)]:
        R=isqrt(T//p)
        for x in range(-R,R+1):
            for y in range(-R,R+1):
                r=(x,y); V=p*N(r)
                if T<=2*V<=2*T and gcd(N(r),Q*p*other)==1:
                    us.append(mul(cj(fs[p]),r));types.append(p)
    words=[frozenset(z) for z in product(*blocks)];k=len(words); assert len(us)>=k and len(set(types))==2
    A=[];B=[]
    for i,u in enumerate(us):
        s=words[i%k];t=words[(i//k+i)%k]|{p1,p2};v=cj(u)
        A.append((coord(fs,s,u),s,u)); B.append((coord(fs,t,v),t,v))
    r=audit(fs,A,B);assert r['gcd']==1 and r['stats'].get('repeats',0)==0 and W>4*T
    assert r['A_words']==r['B_words']==k and r['K']*(2*r['n']-1)>=r['n']**2
    assert all(gcd(N(u),Q)==1 and T<=2*N(u)<=2*T for _,_,u in A+B)
    # At least one of each pair of opposite large prime orientations is unfilled.
    assert all((p1 in s)!=(p1 in t) and (p2 in s)!=(p2 in t) for _,s,_ in A for _,t,_ in B)
    r.update(p1=p1,p2=p2,blocks=blocks,T=T,type_counts=[types.count(p1),types.count(p2)],common_W=W)
    return r

def main():
    cs=[compact(ps,T,mode) for ps,T,mode in [([5,13],40,0),([5,13],40,1),([5,13],40,2),([5,13,17],24,0),([5,13,17],24,1),([5,13,17],48,2)]]
    hs=[high(p1,p2,blocks) for p1,p2,blocks in [(2029,2053,[[5,13],[17,29]]),(3001,4001,[[5,13,17],[29,37,41]]),(5009,10009,[[5,13],[17,29]])]]
    return dict(compact=cs,high=hs)

if __name__=='__main__':print(json.dumps(main(),indent=2))
