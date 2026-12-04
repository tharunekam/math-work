"""Independent rank proof over F43(sqrt(33)), using Taylor series and all three unknown polynomials."""
from pathlib import Path
from functools import lru_cache
import itertools,json,hashlib
import numpy as np

ROOT=Path(__file__).resolve().parent
src=ROOT.parent/'elliptic-search'
P=43; cap=54
def elt(a,b):return a%P+P*(b%P)
def add(x,y):return elt(x%P+y%P,x//P+y//P)
def neg(x):return elt(-(x%P),-(x//P))
def mul(x,y):
    a,b=x%P,x//P;c,d=y%P,y//P
    return elt(a*c+33*b*d,a*d+b*c)
def inv(x):
    a,b=x%P,x//P
    m=pow((a*a-33*b*b)%P,-1,P)
    return elt(a*m,-b*m)
sqrt={mul(x,x):x for x in range(P*P)}
def coeff(x,n):return x[n] if 0<=n<len(x) else 0
def sumk(xs):
    a=b=0
    for x in xs:a+=x%P;b+=x//P
    return elt(a,b)
def conv(x,y,n=cap):
    return [sumk(mul(x[i],y[j-i]) for i in range(max(0,j+1-len(y)),min(j+1,len(x)))) for j in range(min(n,len(x)+len(y)-1))]
def divide(x,y,n=cap):
    out=[];yi=inv(y[0])
    for j in range(n):
        out.append(mul(yi,add(coeff(x,j),neg(sumk(mul(y[t],out[j-t]) for t in range(1,min(j+1,len(y))))))))
    return out
def square_root(x,n):
    if x[0] not in sqrt:return None
    s=[sqrt[x[0]]];a=inv(add(s[0],s[0]))
    for j in range(1,n):
        s.append(mul(a,add(coeff(x,j),neg(sumk(mul(s[i],s[j-i]) for i in range(1,j))))))
    return s
def times(x,c):return [mul(t,c) for t in x]
def sub(x,y):
    return [add(coeff(x,i),neg(coeff(y,i))) for i in range(max(len(x),len(y)))]
def rank(M):
    M=M.copy()%P;n=0
    for j in range(M.shape[1]):
        nz=np.flatnonzero(M[n:,j])
        if not len(nz):continue
        t=int(nz[0])+n
        if n!=t:M[[n,t]]=M[[t,n]]
        lead=pow(int(M[n,j]),-1,P)
        if n+1<M.shape[0]:
            C=M[n+1:,j:j+1]*lead%P
            M[n+1:,j:]=(M[n+1:,j:]-C*M[n,j:])%P
        n+=1
        if n==M.shape[0]:break
    return n
def taylor(poly,t0):
    out=[]
    for c in reversed(poly):
        out=conv(out,[t0,1]) if out else []
        if not out:out=[c]
        else:out[0]=add(out[0],c)
    return out
def build_cols(series,u0):
    # Column i is the Taylor expansion of series*(u0+y)^i.
    cols=[]; c=series+[0]*(cap-len(series))
    for i in range(30):
        cols.append([z for t in c for z in (t%P,t//P)])
        c=[add(mul(u0,c[j]),coeff(c,j-1)) for j in range(cap)]
    return np.asarray(cols,dtype=np.int32).T
def run():
    lines=(src/'full-conic-input-43.txt').read_text().splitlines()
    assert list(map(int,lines[0].split()))==[43,2]
    def poly(line):
        n,*a=map(int,line.split());assert n==len(a);return a
    D,Nv,Nc=map(poly,lines[1:4])
    assert pow(33,(P-1)//2,P)==P-1
    roots=[w for w in range(P*P) if taylor(D,w)[0]==0];assert len(roots)==2 and all(w//43 for w in roots)
    w=roots[0]
    dt,vs,cs=[taylor(a,w) for a in (D,Nv,Nc)]
    assert dt[0]==0 and dt[1]!=0
    nf=int(lines[4]); f0=[poly(a) for a in lines[5:5+nf]];lids=[list(map(int,a.split())) for a in lines[6+nf:]]
    assert len(lids)==int(lines[5+nf])==64 and len(set(map(tuple,lids)))==64
    f=[taylor(a,w) for a in f0]
    @lru_cache(None)
    def fact(mask):
        a=[1];deg=0
        for i,t in enumerate(f):
            if (mask>>i)&1:a=conv(a,t);deg+=len(f0[i])-1
        return a,deg
    allrows={}
    for line in (src/'full-conic-3-27-p43.tsv').read_text().splitlines():
        d,i,s,t,cols,r,*_=map(int,line.split());key=(d,i,s,t)
        assert key not in allrows;allrows[key]=None if r<0 else cols-r
    dead=full=0;survivors=[];tested=set();identity=build_cols([1],w)
    zcols=np.zeros(identity.shape,dtype=np.int32)
    def block(C,lo,hi,ncols):return C[2*lo:2*hi,:ncols]
    for i,(ma,mb,mc) in enumerate(lids):
        A,a=fact(ma);B,b=fact(mb);C,c=fact(mc)
        assert all(d%2==0 for d in [a,b,c])
        right1=sub(vs,dt);right2=sub(cs,conv(dt,dt))
        E=build_cols(sub(divide(conv(vs,A),right1),divide(conv(cs,A),right2)),w)
        data=[]
        for ns in [1,2]:
            v1=square_root(divide(conv(vs,A),times(B,ns)),cap)
            v2=square_root(divide(conv(cs,A),times(C,ns)),cap)
            one=None if v1 is None else (build_cols(v1,w),build_cols(divide(conv(times(B,ns),v1),right1),w))
            two=None if v2 is None else (build_cols(v2,w),build_cols(divide(conv(times(C,ns),v2),right2),w))
            data.append((one,two))
        for s,t in itertools.product([1,2],repeat=2):
            one=data[s-1][0];two=data[t-1][1]
            for d in range(3,28,2):
                l,j,h=d-a//2+1,d+1-b//2+1,d+2-c//2+1
                if min(l,j,h)<=0:continue
                key=(d,i,s,t);tested.add(key)
                if one is None or two is None:
                    assert allrows[key] is None;dead+=1;continue
                S,U=one;T,V=two
                M=np.block([[block(S,0,d,l),-block(identity,0,d,j),block(zcols,0,d,h)],
                            [block(T,0,d,l),block(zcols,0,d,j),-block(identity,0,d,h)],
                            [block(E,d,2*d,l),-block(U,d,2*d,j),block(V,d,2*d,h)]])
                nullity=l+j+h-rank(M)
                assert nullity==allrows[key],(key,nullity,allrows[key])
                if nullity:survivors.append([*key,nullity])
                else:full+=1
    assert tested==set(allrows) and len(tested)==3328
    out=dict(input_sha256=hashlib.sha256((src/'full-conic-input-43.txt').read_bytes()).hexdigest(),source_result_sha256=hashlib.sha256((src/'full-conic-3-27-p43.tsv').read_bytes()).hexdigest(),total=len(tested),infeasible_squareclasses=dead,full_rank=full,survivors=survivors,infinity_root_in_basis_1_sqrt33=[w%P,w//P])
    (ROOT/'rank-replay.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)
if __name__=='__main__':run()
