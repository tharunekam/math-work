"""Independent exact arithmetic replay for correlated rotations and two-pin energy."""
from itertools import product, combinations
from math import gcd, isqrt
from collections import Counter
from random import Random
import json

def primes(start):
    found=[]
    p=start+(1-start)%4
    while len(found)<3:
        if p>=5 and all(p%d for d in range(2,isqrt(p)+1)):
            for a in range(1,isqrt(p)+1):
                b=isqrt(p-a*a)
                if b and a*a+b*b==p:
                    found.append((p,a,b)); break
        p+=4
    return found

def polyprod(fs):
    # Multiply in Z[X], then evaluate X=i; distinct from iterative Gaussian multiply.
    cs=[1]
    for a,b in fs:
        ds=[0]*(len(cs)+1)
        for j,c in enumerate(cs): ds[j]+=a*c; ds[j+1]+=b*c
        cs=ds
    return (sum(c*(-1)**(j//2) for j,c in enumerate(cs) if j%2==0),
            sum(c*(-1)**(j//2) for j,c in enumerate(cs) if j%2==1))

def sq(w,a,b):
    v,u=w; x,y=a; z,t=b
    return (v*v+u*u)*(x*x+y*y+z*z+t*t)-2*((v*v-u*u)*(x*z+y*t)+2*v*u*(y*z-x*t))

def direct(w,a,b):
    v,u=w;x,y=a;z,t=b
    return (v*(x-z)+u*(y+t))**2+(v*(y-t)-u*(x+z))**2

def diameter2(A):
    return max((x-z)**2+(y-t)**2 for x,y in A for z,t in A)

blocks=[primes(s) for s in (5,100,10000,1000000,100000000)]
rep=[]
for k in range(1,6):
    bs=blocks[:k]; w=polyprod((a,b) for block in bs for _,a,b in block)
    words=list(product(range(3),repeat=k))
    A=[polyprod((a,b) for j,block in enumerate(bs) for l,(_,a,b) in enumerate(block) if l!=word[j]) for word in words]
    for unit in range(4):
        B=[[(x,-y),(y,x),(-x,y),(-y,-x)][unit] for x,y in A]
        labels=set(); g=0; tests=0
        for i,a in enumerate(A):
            row=[]
            for j,b in enumerate(B):
                val=sq(w,a,b); assert val==direct(w,a,b) and val>0
                row.append(val); labels.add(val);g=gcd(g,val)
                for h,block in enumerate(bs):
                    for l,(p,_,_) in enumerate(block):
                        assert (val%p==0)==(words[i][h]!=l or words[j][h]!=l); tests+=1
            assert len(set(row))==len(row)
        n=len(A);q=w[0]**2+w[1]**2
        assert diameter2(A)*diameter2(B)<q*q
        assert len(labels)==n*(n+1)//2 and g==2
        rep.append(dict(k=k,n=n,unit=unit,palette=len(labels),gcd=g,prime_tests=tests,mixed_pairs=n*n))

# Diverse sparse and dense masks, including collisions well outside the small-diameter regime.
rng=Random(66164); total=Counter(); max_mult=0
for v in range(1,9):
    for u in range(0,9):
        if gcd(v,u)!=1 or (v+u)%2==0:continue
        w=(v,u);q=v*v+u*u
        for r in (1,2,4,7,12):
            grid=list(product(range(-r,r+1),repeat=2))
            for it in range(5):
                m=min(len(grid),12+it*3);n=min(len(grid),10+it*4)
                A=rng.sample(grid,m);B=rng.sample(grid,n)
                D2=diameter2(A);Db2=diameter2(B)
                values=[[sq(w,a,b) for b in B] for a in A]
                assert all(val==direct(w,a,b) for a,row in zip(A,values) for b,val in zip(B,row))
                K=len({v for row in values for v in row}); E=sum(sum(c*c for c in Counter(row).values()) for row in values)
                cap=0; pair_total=0
                for i,j in combinations(range(n),2):
                    dx=B[i][0]-B[j][0];dy=B[i][1]-B[j][1];g=gcd(dx,dy);dx//=g;dy//=g
                    X=(v*v-u*u)*dx-2*v*u*dy;Y=(v*v-u*u)*dy+2*v*u*dx
                    h=gcd(X,Y);d2=dx*dx+dy*dy
                    assert d2%h==0
                    pins=[a for a,row in zip(A,values) if row[i]==row[j]];T=len(pins)
                    bound=min(m,1+isqrt(D2*h*h//(q*q*d2)))
                    assert T<=bound
                    for a,b in combinations(pins,2):
                        ax=a[0]-b[0];ay=a[1]-b[1]
                        assert X*ax+Y*ay==0
                        assert (ax*ax+ay*ay)*d2>=q*q
                        # Divide (a-a') conjugate(d) by w² using exact rational components.
                        x=ax*dx+ay*dy;y=ay*dx-ax*dy
                        assert (x*(v*v-u*u)+y*2*v*u)%(q*q)==0
                        assert (y*(v*v-u*u)-x*2*v*u)%(q*q)==0
                        total['two_pin_divisibility_checks']+=1
                    max_mult=max(max_mult,T);cap+=2*bound;pair_total+=2*T
                    total['pair_direction_checks']+=1
                    total['nonzero_collision_pairs']+=T>0
                assert E==m*n+pair_total and K*E>=m*n*n and K*(m*n+cap)>=m*n*n
                if D2*Db2<q*q:assert K*(m*n+n*(n-1))>=m*n*n
                total['configurations']+=1;total['mixed_pairs']+=m*n
assert sq((2,1),(0,0),(1,0))==sq((2,1),(0,0),(-1,0))
assert sq((2,1),(-4,3),(1,0))==sq((2,1),(-4,3),(-1,0))
print(json.dumps({'correlated':rep,'arbitrary_masks':dict(total),'maximum_collision_pin_count':max_mult,'sharp_spacing_example':True},indent=2))
