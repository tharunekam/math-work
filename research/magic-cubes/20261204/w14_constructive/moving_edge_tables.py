"""Local images of a moving edge on three Fermat twists."""
from array import array
import struct,sys
from sympy import primerange
from moving_edges import *
D,H,L=map(int,sys.argv[1:]);sz=2*H+1;offsets=indices(D)
pref=HERE/f'moving_{D}_{H}_{L}'
def build(p):
    def mod(a):return a.numerator*inv[a.denominator%p]%p
    inv=[0]+[pow(k,-1,p) for k in range(1,p)]
    def pt(a):return None if a is None or a[0].denominator%p==0 else tuple(map(mod,a))
    def plus(a,b):
        if a is None:return b
        if b is None:return a
        x,y=a;u,v=b
        if x==u and (y+v)%p==0:return None
        m=(3*x*x*inv[2*y%p] if x==u else (v-y)*inv[(u-x)%p])%p
        z=(m*m-x-u)%p;return z,(m*(x-z)-y)%p
    def neg(a):return None if a is None else (a[0],-a[1]%p)
    def subgroup(bs):
        group={None}
        for v in bs:
            if v in group:continue
            a=v;more=set()
            while a not in group:
                more.update(plus(a,z) for z in group);a=plus(a,v)
            group.update(more)
        return group
    def mults(gs,h):
        out=[]
        for g in gs:
            row=[None]
            for i in range(h):row.append(plus(row[-1],g))
            out.append(list(map(neg,row[:0:-1]))+row)
        return out
    def yval(P,Q,A,N,lam):
        x,y=Q
        if P is None or P==(x,-y%p):return 3*A*lam%p
        u,v=P
        m=(-3*x*x*inv[2*y%p] if x==u else (y-v)*inv[(u-x)%p])%p
        return None if m==A else lam*(6*N*inv[(m-A)%p]+3*A)%p
    Qgens=list(map(pt,kernel));LH=mults(list(map(pt,lifts)),D)
    Rgens=[list(map(pt,G)) for G in bases];groups=[subgroup(g) for g in Rgens]
    ys=[{None if R is None else R[1] for R in group} for group in groups]
    weight=subgroup(Qgens);pivot=pt(p0);t=pt(T)
    centers=[plus(pivot,w) for w in weight]
    triples=[(P,plus(P,t),plus(P,neg(t))) for P in centers]
    pts=[None]+sorted(groups[0]-{None});rid={a:i for i,a in enumerate(pts)}
    R=mults(Rgens[0],H)
    lr=[array('H',(rid[plus(a,b)] for a in R[i] for b in R[i+1])) for i in (0,2)]
    rsum=array('H',(rid[plus(a,b)] for a in pts for b in pts))
    mco=list(map(mod,coeffs));ld={}
    table=[];qids=[]
    for n in offsets:
        h=None
        for g,i in zip(LH,n):h=plus(h,g[i+D])
        if h not in ld:
            ld[h]=len(table)
            if h is None or h[0]==0:table.append(bytes([1])*len(pts))
            else:
                X,Y=h;r=(Y+36*d)*inv[3*X%p]%p;s=(Y-36*d)*inv[3*X%p]%p
                A=(r+s)%p;N=(r*r+r*s+s*s)%p;Q=(r*s%p,(r**3+s**3)*inv[2]%p)
                if N==0:table.append(bytes([1])*len(pts))
                else:
                    lam=[m*N%p for m in mco];ok=set()
                    for P,P1,P2 in triples:
                        if yval(P1,Q,A,N,lam[1]) in ys[1] and yval(P2,Q,A,N,lam[2]) in ys[2]:
                            ok.add(yval(P,Q,A,N,lam[0]))
                    table.append(bytes((None if z is None else z[1]) in ok for z in pts))
        qids.append(ld[h])
    frac=sum(sum(table[i]) for i in qids)/(len(qids)*len(pts))
    # Positive controls for the two original edges, in the given orientations.
    for qi,ri in (([1,0,0,0],[0,-1,0,0]),([0,1,0,0],[0,0,-1,0])):
        idx=qids[offsets.index(tuple(qi))]
        z=None
        for a,g in zip(ri,R):z=plus(z,g[a+H])
        assert table[idx][rid[z]],(p,qi,ri)
    return frac,p,len(pts),array('H',qids),*lr,rsum,table
data=[]
for p0i in primerange(5,L+1):
    p=int(p0i)
    if 6*d%p:
        if any(x.numerator%p==0 or x.denominator%p==0 for x in coeffs):continue
        result=build(p)
        if result[0]<.9999:data.append(result)
data.sort(key=lambda x:x[:2])
with pref.with_suffix('.bin').open('wb') as b:
    b.write(struct.pack('=IIII',D,H,len(offsets),len(data)))
    for frac,p,n,qids,left,right,rsum,tbl in data:
        b.write(struct.pack('=III',p,n,len(tbl)))
        for z in (qids,left,right,rsum):z.tofile(b)
        for row in tbl:b.write(row)
print('offset coordinates',len(offsets),'source coordinates',sz**4,'prime count',len(data))
print('mean local proportions',[(p,round(fr,4)) for fr,p,*xx in data])
