"""Verify residue field arithmetic, Frobenius signs, the 45 rectangles and the center fibers."""
from functools import lru_cache
from itertools import product
from collections import defaultdict

MASKS=(10018860,11043092)

def centers(p):
    def F(x):return x*(x*x-1)*(x*x-4)%p
    image={(p,3),(p,p-3),(2,-30%p)}
    for x in range(1,p):
        inv=pow(x,-1,p);value=2*F(x)%p
        for y in range(p):
            if F(y)==value:
                t=y*inv%p
                image.add((t,(2*(pow(t,5,p)-2)*x*x-5*(pow(t,3,p)-2))%p))
    return image

def residue_flags(raw,dirs):
    p,mod,roots,places=raw;d=len(mod)-1
    def ext(v):
        if isinstance(v,int):v=[v]
        return tuple([x%p for x in v]+[0]*(d-len(v)))
    one,zero=ext(1),ext(0); neg=lambda v:tuple(-x%p for x in v)
    add=lambda x,y:tuple((a+b)%p for a,b in zip(x,y))
    def mul(x,y):
        c=[0]*(2*d-1)
        for j,yj in enumerate(y):
            for i,xi in enumerate(x):c[i+j]+=xi*yj
        for i in reversed(range(d,len(c))):
            k=c[i]%p
            if k:
                for j,mj in enumerate(mod[:-1]):c[i-d+j]-=k*mj
        return tuple(a%p for a in c[:d])
    def power(x,n):
        z=one
        while n:
            if n&1:z=mul(z,x)
            n//=2
            if n:x=mul(x,x)
        return z
    def evaluate(co,x):
        v=zero
        for c in reversed(co):v=add(mul(v,x),c)
        return v
    @lru_cache(None)
    def leg(x,f):
        if x==zero:return 0
        y=power(x,(p**f-1)//2)
        if y==one:return 1
        assert y==neg(one)
        return -1
    @lru_cache(None)
    def sqrt(x,f,ns):
        if x==zero:return zero
        if leg(x,f)<0:return None
        q=p**f-1;s=0
        while not q%2:q//=2;s+=1
        c=power(ns,q);t=power(x,q);R=power(x,(q+1)//2)
        while t!=one:
            k=1;z=mul(t,t)
            while z!=one:z=mul(z,z);k+=1
            assert k<s
            b=power(c,2**(s-k-1));R=mul(R,b);c=mul(b,b);t=mul(t,c);s=k
        assert mul(R,R)==x
        return R
    roots=list(map(ext,roots))
    co=[36*9**5,32*9**4,0,-100*9**2,0,32,1]
    assert len(set(roots))==6 and all(evaluate(list(map(ext,co)),r)==zero for r in roots)
    fp=[roots.index(power(r,p)) for r in roots];cy=[];seen=set()
    for i in range(6):
        if i in seen:continue
        c=[];j=i
        while j not in seen:c.append(j);seen.add(j);j=fp[j]
        assert j==i;cy.append(c)
    allflags=set();flags=[]
    alpha=[power(add(ext(-18),neg(r)),p**d-2) for r in roots]
    def box_id(flag):
        a,b,c,d=flag
        return tuple(sorted((tuple(sorted((a,b))),tuple(sorted((c,d))))))
    for f,qs,lam,V,us in places:
        q=ext(qs);lam=ext(lam);I=[i for i,r in enumerate(roots) if evaluate(list(map(ext,V)),r)==zero]
        assert len(I)==4
        boxes=[]
        for j in I[1:]:
            i=I[0];k,l=sorted(set(I)-{i,j})
            if neg(mul(mul(q,q),add(mul(alpha[i],alpha[j]),mul(alpha[k],alpha[l]))))==lam:boxes.append([i,j,k,l])
        assert len(boxes)==1
        box=boxes[0];target=[leg(ext(v),f) for v in us];flags.append((box,f,target))
        v=box
        for h in range(f):
            bid=box_id(v);assert bid not in allflags;allflags.add(bid);v=[fp[i] for i in v]
        assert box_id(v)==box_id(box)
    assert len(allflags)==45
    least_nonsquare=next(i for i in range(2,p) if pow(i,(p-1)//2,p)!=1)
    nsc=[]
    for cyc in cy:
        r=roots[cyc[0]];f=len(cyc)
        val=[add(r,ext(k)) for k in range(p)]
        val+=[ext(least_nonsquare)]
        nsc.append(next(a for a in val if leg(a,f)<0))
    def allowed(t,tag):
        a=ext(9*t)
        for scalar in [one,ext(least_nonsquare)]:
            values=[mul(scalar,al if t==p else mul(add(a,neg(r)),al)) for al,r in zip(alpha,roots)]
            H=[zero]*6
            for cyc,ns in zip(cy,nsc):
                u=sqrt(values[cyc[0]],len(cyc),ns)
                if u is None:break
                for i in cyc:H[i]=u;u=power(u,p)
                assert u==H[cyc[0]] and all(mul(H[i],H[i])==values[i] for i in cyc)
            else:
                for signs in product((1,-1),repeat=len(cy)):
                    if signs[0]==-1:continue
                    h=list(H)
                    for cyc,s in zip(cy,signs):
                        if s<0:
                            for i in cyc:h[i]=neg(h[i])
                    sums={}
                    for i in range(6):
                        for j in range(i):
                            v=add(h[i],h[j])
                            if v==zero:
                                assert t==(p-2)
                                v=mul(mul(h[i],add(alpha[i],neg(alpha[j]))),ext(pow(2,-1,p)))
                            sums[j,i]=v
                    for (i,j,k,l),f,chars in flags:
                        cross=one
                        for a1 in (i,j):
                            for a2 in (k,l):cross=mul(cross,sums[tuple(sorted((a1,a2)))])
                        if leg(cross,f)!=chars[tag]:break
                    else:return True
        return False
    for n,k,tag in [(-2,1,2),(-1,2,3),(-16,5,0)]:
        assert allowed(n*pow(k,-1,p)%p,tag),(p,n,k,tag)
    return {m:sorted(t for t in dirs if allowed(t,idx)) for idx,m in enumerate(MASKS)}
