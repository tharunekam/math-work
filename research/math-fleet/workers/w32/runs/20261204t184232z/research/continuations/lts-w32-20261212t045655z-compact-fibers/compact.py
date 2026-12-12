from collections import Counter
from itertools import product
from math import gcd, prod, isqrt
import json

# Count unordered nonreflection equal-norm pairs in the full shifted integer box.
# z=(c+R*x,R*y). Primitive direction has R | u (odd R, gcd(c,R)=1).
def directional(R,c,k,ax=0,ay=0):
    lo,hi=-ax,k-1-ax; ly,hy=-ay,k-1-ay
    # Use positive horizontal direction; vertical reflection excluded.
    total=0; dirs=0
    for u in range(R,k,R):
        for v in range(-k+1,k):
            if gcd(u,abs(v))!=1: continue
            M=max(u,abs(v)); dirs+=1
            for g in range(1,(k-1)//M+1):
                # 2*(u*x+v*y) = -2*c*(u/R)-g*(u*u+v*v)
                rhs=-2*c*(u//R)-g*(u*u+v*v)
                if rhs%2: continue
                q=rhs//2
                xl,xh=lo,hi-g*u
                yl,yh=max(ly,ly-g*v),min(hy,hy-g*v)
                if xl>xh or yl>yh:continue
                if v==0:
                    if q%u==0 and xl<=q//u<=xh:total+=yh-yl+1
                else:
                    for x in range(xl,xh+1):
                        z=q-u*x
                        if z%v==0 and yl<=z//v<=yh:total+=1
    return total,dirs

def pin_box(R,c,k,ax,ay):
    hist=Counter(); byx=Counter(); maxxs=0
    for x in range(-ax,k-ax):
        for y in range(-ay,k-ay):
            N=(c+R*x)**2+(R*y)**2
            hist[N]+=1;byx[N,x]+=1
    pairs=sum(v*(v-1)//2 for v in hist.values())
    refl=sum(v*(v-1)//2 for v in byx.values())
    exact,dirs=directional(R,c,k,ax,ay)
    assert exact==pairs-refl,(R,c,k,ax,ay,exact,pairs,refl)
    return dict(R=R,c=c,k=k,pin=[ax,ay],K=len(hist),maxFiber=max(hist.values()),pairs=pairs,reflections=refl,nonreflection=exact,directions=dirs)

def tags(groups,delta):
    ps=[p for pair in groups for p in pair];T=prod(ps)
    assert gcd(T,delta)==1
    def crt(bits):return sum(b*delta*(T//p)*pow(T//p,-1,p) for p,b in zip(ps,bits))%T
    A=[];B=[]
    for reverse_word in product(range(2),repeat=len(groups)):
        word=reverse_word[::-1]
        A.append(crt([x for b in word for x in (b,b)]))
        B.append(crt([x for b in word for x in (b,1-b)]))
    assert len(set(A+B))==len(A)+len(B)
    return T,A,B

def full_case(groups,k,delta):
    T,A,B=tags(groups,delta); n=len(A)*k*k
    hist=Counter(); sup={}; bysupport={}; gcdall=0
    for a in A:
        for b in B:
            d=b-a; D=gcd(d,T);R=T//D;c=d//D
            assert gcd(c,R)==1
            for x in range(1-k,k):
                for y in range(1-k,k):
                    N=(d+T*x)**2+(T*y)**2
                    assert N>0 and gcd(N,T)==D and N%(D*D)==0
                    hist[N]+=(k-abs(x))*(k-abs(y))
                    if N in sup:assert sup[N]==D
                    sup[N]=D;gcdall=gcd(gcdall,N)
                    bysupport.setdefault(D,set()).add(N)
    assert sum(hist.values())==n*n
    # actual central and corner pins, all tags; compare direction formula
    pp=[]
    for a in A:
        for b in B:
            D=gcd(b-a,T);R=T//D;c=(b-a)//D
            for ax,ay in [(0,0),(k//2,k//2)]: pp.append(pin_box(R,c,k,ax,ay))
    return dict(groups=groups,k=k,delta=delta,n=n,K=len(hist),edges=n*n,maxEdgeFiber=max(hist.values()),gcd=gcdall,tagPalettes={str(d):len(v) for d,v in bysupport.items()},pinNonreflection=sum(v['nonreflection'] for v in pp),maxPinFiber=max(v['maxFiber'] for v in pp),pins=pp)

def sparse_case(groups,k,quota,delta,mode):
    T,A,B=tags(groups,delta)
    base=list(product(range(k),repeat=2))
    def mask(t,side):
        if mode=='disk':return sorted(base,key=lambda xy:((2*xy[0]-k+1)**2+(2*xy[1]-k+1)**2,xy))[:quota]
        if mode=='stride':return [base[i*len(base)//quota] for i in range(quota)]
        # Mask arranged by residue of x+y, with tag-dependent offset.
        return sorted(base,key=lambda xy:((xy[0]+xy[1]+t+side)%5,xy))[:quota]
    aa=[(r+T*x,T*y,r,x,y) for i,r in enumerate(A) for x,y in mask(i,0)]
    bb=[(r+T*x,T*y,r,x,y) for i,r in enumerate(B) for x,y in mask(i,1)]
    n=len(aa); assert n==len(bb) and len(set((x,y) for x,y,*_ in aa+bb))==2*n
    pal=set();gc=0; maxf=0; minpin=n; nonref=0
    for a in aa:
        H=Counter(); J=Counter()
        for b in bb:
            dx=b[0]-a[0];dy=b[1]-a[1];N=dx*dx+dy*dy;D=gcd(b[2]-a[2],T)
            assert gcd(N,T)==D and N%(D*D)==0
            pal.add(N);gc=gcd(gc,N);H[N]+=1;J[N,dx]+=1
        maxf=max(maxf,max(H.values()));minpin=min(minpin,len(H));nonref+=sum(v*(v-1)//2 for v in H.values())-sum(v*(v-1)//2 for v in J.values())
    return dict(groups=groups,k=k,quota=quota,delta=delta,mode=mode,n=n,K=len(pal),edges=n*n,gcd=gc,maxPinFiber=maxf,minPin=minpin,nonreflection=nonref)

if __name__=='__main__':
    full=[full_case(groups,k,d) for groups,k in [([(5,13)],8), ([(5,13)],24), ([(5,13)],48), ([(5,13)],96), ([(5,17)],48), ([(13,17)],48), ([(5,13),(17,29)],16), ([(5,13),(101,109)],12)] for d in [1,2]]
    sparse=[sparse_case(groups,k,q,d,m) for groups,k,q in [([(5,13)],24,128), ([(5,13)],48,128), ([(5,13),(17,29)],16,48), ([(5,13),(101,109)],12,48)] for d in [1,2] for m in ['disk','stride','residue']]
    # Large actual fiber search at one pin; no inference about full palette.
    boxes=[pin_box(R,c,k,k//2,k//2) for R in [5,13,17,29,65] for c in [1,2] for k in [32,64,128,256]]
    print(json.dumps(dict(full=full,sparse=sparse,boxes=boxes),indent=2))
