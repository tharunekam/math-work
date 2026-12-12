#!/usr/bin/env python3
"""Independent exact Cartesian replay of the reciprocal-shell experiment."""
from collections import defaultdict
from itertools import combinations, product, permutations
from math import gcd, prod, isqrt
import json

def plus(a,b): return tuple(x+y for x,y in zip(a,b))
def minus(a,b): return tuple(x-y for x,y in zip(a,b))
def times(k,a): return tuple(k*x for x in a)
def gaussian(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def sq(a): return sum(x*x for x in a)
def gap(a): return max(a)-min(a)
def bit(t,i): return (t>>i)&1

def split(p):
    for x in range(1,isqrt(p)+1):
        y=isqrt(p-x*x)
        if y*y+x*x==p and y: return (x,y)
    raise ValueError(p)

def shell(primes,rx,ry):
    r=rx*ry; groups=defaultdict(list)
    fs=[split(p) for p in primes]
    for signs in product((-1,1),repeat=len(fs)):
        z=(1,0)
        for (x,y),sgn in zip(fs,signs): z=gaussian(z,(x,sgn*y))
        for unit in [(1,0),(0,1),(-1,0),(0,-1)]:
            x,y=gaussian(z,unit)
            if x%ry==y%rx==0 and gcd(x,rx)==gcd(y,ry)==1:
                groups[(x%r,y%r)].append((x,y))
    k=min(groups,key=lambda v:(-len(groups[v]),f'{v[0]},{v[1]}'))
    return sorted(groups[k])

def setup(spec,symmetric=False):
    pairs=spec['pairs']; g=len(pairs); H=1<<g
    T=prod(p*q for p,q,_ in pairs); D=prod(p for p,q,_ in pairs); R=T//D
    rx=prod(q for p,q,k in pairs if k==0); ry=R//rx
    base_shell=shell(spec['compact'],rx,ry) if 'compact' in spec else None
    m=spec['m']
    lam=[D*base_shell[0][k]%q if base_shell else 1 for p,q,k in pairs]
    # Direct modular idempotents, not iterative CRT.
    idempotent={u:(T//u)*pow(T//u,-1,u) for p,q,k in pairs for u in (p,q)}
    def residue(word,color):
        return tuple(sum(bit(word,i)*idempotent[p]+(bit(word,i)^color)*lam[i]*idempotent[q] for i,(p,q,k) in enumerate(pairs) if k==axis)%T for axis in (0,1))
    ta=[residue(t,0) for t in range(H)]; tb=[residue(t,1) for t in range(H)]
    A=[None]*H; B=[None]*H; C=[None]*H
    def block(t):
        a,b=ta[t],tb[t]; v=minus(b,a); assert all(x%D==0 for x in v)
        if base_shell is not None:
            w=[(D*x*(-1)**bit(t,0),D*y*(-1)**bit(t,1)) for x,y in base_shell[:m]]
        else:
            powers=[(1,0)]
            for j in range(m-1): powers.append(gaussian(powers[-1],(1,R)))
            w=[gaussian(v,gaussian(powers[j],(powers[m-1-j][0],-powers[m-1-j][1]))) for j in range(m)]
        assert len(set(w))==m and len({sq(u) for u in w})==1
        return ([plus(a,minus(w[0],u)) for u in w],[plus(a,u) for u in w],[plus(a,minus(u,w[0])) for u in w])
    # Optional common two-axis reflection group: every tag orbit has four members.
    mx=sum(1<<i for i,(p,q,k) in enumerate(pairs) if k==0); my=((1<<g)-1)^mx
    center=ta[H-1]
    for t in range(H):
        if A[t] is not None: continue
        a,b,c=block(t)
        flips=((0,False,False),(mx,True,False),(my,False,True),(mx^my,True,True)) if symmetric else ((0,False,False),)
        for mask,fx,fy in flips:
            tt=t^mask
            def reflect(v): return (center[0]-v[0] if fx else v[0],center[1]-v[1] if fy else v[1])
            A[tt]=list(map(reflect,a)); B[tt]=list(map(reflect,b)); C[tt]=list(map(reflect,c))
            assert all(tuple(x%T for x in v)==ta[tt] for v in A[tt]+C[tt])
            assert all(tuple(x%T for x in v)==tb[tt] for v in B[tt])
    def flatten(blocks): return [(v,t,j) for t,ls in enumerate(blocks) for j,v in enumerate(ls)]
    def support(a,b):
        d=rx=ry=1
        for i,(p,q,k) in enumerate(pairs):
            r,h=(q,p) if bit(a,i)==bit(b,i) else (p,q)
            d*=h
            if k==0: rx*=r
            else: ry*=r
        return d,rx,ry
    return flatten(A),flatten(B),flatten(C),T,H,m,support

PERMS=[(p,(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))) for p in permutations(range(4))]
def det4(rows): return sum(sign*prod(rows[i][p[i]] for i in range(4)) for p,sign in PERMS)

def analyze(A,B,T,H,m,support,mirror):
    n=len(A); assert n==len(B) and len({v for v,t,j in A+B})==2*n
    allL=set(); same=set(); cross=set(); d0=0
    dist=[[sq(minus(a[0],b[0])) for b in B] for a in A]
    for i,j in product(range(n),repeat=2):
        L=dist[i][j]; d,rx,ry=support(A[i][1],B[j][1]); assert gcd(L,T)==d and L%(d*d)==0
        allL.add(L); (same if A[i][1]==B[j][1] else cross).add(L); d0=gcd(d0,L)
    maxFiber=[0,0]; large=[0,0]; pinLarge=[0,0]; designated=[0,0]; collisionPairs=pairsChecked=detChecks=0
    for side,(pins,targets,rows) in enumerate(((A,B,dist),(B,A,zip(*dist)))):
        for pin,row in zip(pins,rows):
            fibers=defaultdict(list); foundlarge=False
            for L,t in zip(row,targets): fibers[L].append(t)
            if pin[2]==0 and len({sq(minus(pin[0],v)) for v,t,j in targets if t==pin[1]})==1: designated[side]+=1
            for F in fibers.values():
                size=len(F); maxFiber[side]=max(maxFiber[side],size); collisionPairs+=size*(size-1)//2
                if size<2: continue
                assert len({t for v,t,j in F})==1
                d,rx,ry=support(pin[1],F[0][1]) if side==0 else support(F[0][1],pin[1])
                for (v,_,_),(w,_,_) in combinations(F,2):
                    dx,dy=minus(v,w); assert dx%T==dy%T==0; dx//=T;dy//=T
                    h=gcd(dx,dy); assert dx and dy and (dx//h)%rx==(dy//h)%ry==0; pairsChecked+=1
                # Compressed coordinates may be translated to their rectangle minima.
                xs=[v[0] for v,t,j in F]; ys=[v[1] for v,t,j in F]
                assert all((x-min(xs))%(T*rx)==0 for x in xs) and all((y-min(ys))%(T*ry)==0 for y in ys)
                st=[((x-min(xs))//(T*rx),(y-min(ys))//(T*ry)) for x,y in zip(xs,ys)]
                S=gap([x for x,y in st]); U=gap([y for x,y in st]); assert size<=1+min(S,U)
                if size<5: continue
                large[side]+=1;foundlarge=True
                found=False
                for pts in combinations(st,4):
                    ex=det4([[1,s,t,s*s] for s,t in pts]); ey=det4([[1,s,t,t*t] for s,t in pts])
                    assert rx*rx*ex+ry*ry*ey==0
                    if not ey: continue
                    assert ey%(rx*rx)==ex%(ry*ry)==0
                    assert 27*abs(ey)<=8*S*U**3 and 27*abs(ex)<=8*S**3*U
                    assert 8*(rx*ry*S*U)**2>=27*(rx*ry)**3
                    detChecks+=1;found=True;break
                assert found
            pinLarge[side]+=int(foundlarge)
    assert designated[0]==H
    if mirror: assert designated[1]==H and len(allL)<=n*n-H*(m*m+m-2)//2
    radius=max(abs(x) for v,t,j in A+B for x in v)
    return dict(n=n,K=len(allL),same=len(same),cross=len(cross),edges=n*n,gcd=str(d0),maxFiber=maxFiber,largeBySide=large,pinsWithLarge=pinLarge,designated=designated,collisionPairs=collisionPairs,pairsChecked=pairsChecked,detChecks=detChecks,areaChecks=detChecks,subperiod=radius<T,subperiodSquared=radius<T*T,radius=str(radius),T=str(T))

SPECS=[
 dict(name='compact-5',pairs=[[17,5,0],[29,13,1]],compact=[29,37,61,73,101],m=5),
 dict(name='compact-9',pairs=[[17,5,0],[29,13,1]],compact=[17,29,37,41,53,61,73,89],m=9),
 dict(name='compact-21',pairs=[[17,5,0],[29,13,1]],compact=[17,29,37,41,53,61,73,89],m=21),
 dict(name='orbit-2-5',pairs=[[17,5,0],[29,13,1]],m=5),
 dict(name='orbit-2-8',pairs=[[17,5,0],[29,13,1]],m=8),
 dict(name='orbit-3-5',pairs=[[17,5,0],[37,13,0],[41,29,1]],m=5),
 dict(name='orbit-3-8',pairs=[[17,5,0],[37,13,0],[41,29,1]],m=8),
 dict(name='orbit-4-5',pairs=[[17,5,0],[37,13,0],[41,29,1],[61,53,1]],m=5),
 dict(name='orbit-4-8',pairs=[[17,5,0],[37,13,0],[41,29,1],[61,53,1]],m=8),
 dict(name='orbit-4-12',pairs=[[17,5,0],[37,13,0],[41,29,1],[61,53,1]],m=12),
 dict(name='separated-2-6',pairs=[[1009,5,0],[1013,13,1]],m=6),
 dict(name='separated-4-6',pairs=[[1009,5,0],[1013,13,0],[1021,29,1],[1033,53,1]],m=6),
 dict(name='composite-2-6',pairs=[[17*37,5*41,0],[29*61,13*53,1]],m=6)]

def main():
    assert abs(det4([[1,s,t,t*t] for s,t in [(0,0),(1,1),(0,2),(1,3)]]))==8
    out=[]
    for spec in SPECS:
        A,B,C,T,H,m,support=setup(spec)
        mirror=analyze(A,B,T,H,m,support,True); control=analyze(C,B,T,H,m,support,False)
        a,b,c,T,H,m,support=setup(spec,True)
        sym=analyze(a,b,T,H,m,support,True); symcontrol=analyze(c,b,T,H,m,support,False)
        assert 8*sym['K']<=2*sym['n']**2-H*(m*m+m-2)
        assert 4*symcontrol['K']<=symcontrol['n']**2
        out.append(dict(spec=spec,mirror=mirror,control=control,symmetric=sym,symmetricControl=symcontrol))
    return out

if __name__=='__main__': print(json.dumps(main(),indent=2))
