from itertools import product
import json, math

def palette(m,r,q,heights,phase):
    S=set()
    for i in range(m):
        # same column mixed row differences are odd, independent of phase
        S.update((q*k)**2 for k in range(1,r,2))
        for j in range(i+1,m):
            d=heights[j]-heights[i]
            need=1^phase[i]^phase[j]
            for k in range(-r+1,r):
                if k%2==need:
                    S.add((q*(j-i))**2+(q*k+d)**2)
    return S

def actual(m,r,q,heights,phase):
    a=[];b=[]
    for i in range(m):
        for k in range(r):
            (b if (k+phase[i])%2 else a).append((q*i,q*k+heights[i]))
    assert len(a)==len(b)==m*r//2 and len(set(a+b))==m*r
    return {(x-u)**2+(y-v)**2 for x,y in a for u,v in b}

def search(m,r,q):
    # all normalized offsets in [0,q); first offset may be set to 0 only
    # if instead allow remaining offsets in [-(q-1),q-1]; here first zero
    # scope is explicitly bounded, not general modulo symmetry reduction.
    best=10**9; best_non=10**9; witness=None; witness_non=None; count=0
    for tail in product(range(q),repeat=m-1):
        h=(0,)+tail
        for pt in product(range(2),repeat=m-1):
            p=(0,)+pt
            s=palette(m,r,q,h,p);count+=1
            if len(s)<best:
                best=len(s);witness=[h,p,sorted(s)]
            if any(h) and len(s)<best_non:
                best_non=len(s);witness_non=[h,p,sorted(s)]
    for w in [witness,witness_non]:
        if w: assert actual(m,r,q,*w[:2])==set(w[2])
    base=len(actual(m,r,q,[0]*m,[i%2 for i in range(m)]))
    return dict(m=m,r=r,q=q,n=m*r//2,count=count,best=best,best_non=best_non if witness_non else None,checkerboard=base,witness=witness,witness_non=witness_non)

if __name__=='__main__':
    scopes=[(4,4,2),(4,6,3),(4,8,5),(5,6,3),(6,6,2),(6,6,3),(6,8,3),(8,8,2),(6,6,5),(4,10,7)]
    results=[]
    for args in scopes:
        x=search(*args);results.append(x);print({k:v for k,v in x.items() if not k.startswith('witness')},flush=True)
    with open('search.json','w') as f:json.dump(results,f,indent=2)
