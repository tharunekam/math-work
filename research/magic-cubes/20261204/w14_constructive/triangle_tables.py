"""Join the three full Fermat ratio images and two weighted point images."""
from array import array
import struct,sys
from sympy import primerange
from moving_edges import *
H,L=map(int,sys.argv[1:3]);size=(2*H+1)**4
pref=HERE/f'triangle_{H}_{L}'
ds=(39331,980317,191611)
def build(p):
    inv=[0]+[pow(a,-1,p) for a in range(1,p)]
    def pt(a):
        if a is None or a[0].denominator%p==0:return None
        return tuple(z.numerator*inv[z.denominator%p]%p for z in a)
    def plus(a,b):
        if a is None:return b
        if b is None:return a
        x,y=a;u,v=b
        if x==u and (y+v)%p==0:return None
        m=(3*x*x*inv[2*y%p] if x==u else (v-y)*inv[(u-x)%p])%p
        w=(m*m-x-u)%p;return w,(m*(x-w)-y)%p
    def neg(a):return None if a is None else (a[0],-a[1]%p)
    def subgroup(gs):
        group={None}
        for g in gs:
            if g in group:continue
            line=g;more=set()
            while line not in group:
                more.update(plus(a,line) for a in group);line=plus(line,g)
            group.update(more)
        return group
    def form(a,b):
        a%=p;b%=p
        return a*inv[b]%p if b else (p if a else p+1)
    def rat(P,delta):return 1 if P is None else form(P[1]+36*delta,P[1]-36*delta)
    def homogeneous(x):return (x,1) if x<p else (1,0)
    def indexed(gs,dd):
        coords=[]
        for g in gs:
            row=[None]
            for i in range(H):row.append(plus(row[-1],g))
            coords.append(list(map(neg,row[:0:-1]))+row)
        L0=[plus(a,b) for a in coords[0] for b in coords[1]];L1=[plus(a,b) for a in coords[2] for b in coords[3]]
        image=list(sorted({rat(P,dd) for P in subgroup(gs)}));ids={x:i for i,x in enumerate(image)}
        lookup={(a,b):ids[rat(plus(a,b),dd)] for a in set(L0) for b in set(L1)}
        return image,array('H',(lookup[a,b] for a in L0 for b in L1))
    gs=[list(map(pt,native_basis(b))) for b in ds]
    I,li=indexed(gs[0],ds[0]);J,lj=indexed(gs[1],ds[1])
    allowedZ={rat(P,ds[2]) for P in subgroup(gs[2])}|{p+1}
    wc={p+1}
    for k in subgroup(list(map(pt,kernel))):
        P=plus(pt(p0),k);wc.add(p if P is None else form(P[1]+4*d,8*d))
    ok=bytearray()
    for u in I:
        a,b=homogeneous(u);aa=a**3%p;bb=b**3%p
        for w in J:
            c,e=homogeneous(w)
            if form(c*b,e*a) not in allowedZ:ok.append(0);continue
            cc,ee=c**3%p,e**3%p
            n=cc*bb-aa*ee;m=(cc-ee)*bb
            ok.append(form(n,m) in wc and form(n*bb,m*aa) in wc)
    # The signed coefficient vectors of the two known positive controls.
    for co1,co2 in (([0,0,1,0],[0,1,0,0]),([0,1,0,0],[0,0,1,0])):
        def ident(z):return sum((i+H)*(2*H+1)**(3-j) for j,i in enumerate(z))
        assert ok[li[ident(co1)]*len(J)+lj[ident(co2)]],(p,co1,co2)
    freq=sum(ok)/len(ok)
    return freq,p,len(I),len(J),li,lj,ok
data=[]
for pr in primerange(5,L+1):
    p=int(pr)
    if 6*d*ds[0]*ds[1]*ds[2]%p==0:continue
    out=build(p)
    if out[0]<.985:data.append(out)
data.sort(key=lambda r:r[:2])
with (Path(sys.argv[3]) if len(sys.argv)>3 else pref.with_suffix('.bin')).open('wb') as f:
    f.write(struct.pack('=III',H,size,len(data)))
    for q,p,ni,nj,li,lj,ok in data:
        f.write(struct.pack('=III',p,ni,nj));li.tofile(f);lj.tofile(f);f.write(ok)
print('size each finite Fermat basis box',size,'sieved pairs',(size-1)**2,'prime count',len(data))
print('mean local proportions',[(p,round(q,4)) for q,p,*rr in data])
