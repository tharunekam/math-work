"""Degree-at-most-two points on the intersection of the column curve with its translated inverse."""
from old_orbits import *

def trans(F,Q,T):
    """Apply Q -> T-Q with Q over the quadratic and T over the base field."""
    X,V,O=Q;p=F.p;Y=F.scale(V,-1)
    if T is None:return X,Y,O
    a,b=T
    same=X==a
    collapse=(~O)&same&(F.plus(Y,b)==0)
    diff=(~O)&~same
    m=np.zeros(len(X),dtype=np.int64)
    yb=F.plus(Y,(-b)%p);xb=F.plus(X,(-a)%p)
    m[diff]=F.times(yb[diff],F.inv[xb[diff]])
    double=same&~collapse&~O
    m[double]=3*a*a*pow(2*b,-1,p)%p if b%p else 0
    xx=F.plus(F.plus(F.sqr[m],F.scale(X,-1)),(-a)%p)
    yy=F.plus(F.times(m,F.plus(a,F.scale(xx,-1))),(-b)%p)
    xx[O]=a;yy[O]=b
    return xx,yy,collapse

def code(F,data):
    X,Y,O=data
    return np.where(O,0,1+X+F.q*Y)

def detect(p,u,to_test):
    F=Quad(p);A,B=axis(p,u);rows=column_reductions(F,A,B)
    ds=[fermat(F,rows,0,2,B),fermat(F,rows,1,2,(B-A)%p)]
    raw=tuple(code(F,d) for d in ds)
    # Keep keys as pairs since a packed p^8-sized id can overflow int64.
    lookup={key:i for i,key in enumerate(zip(*raw))}
    assert len(lookup)==len(raw[0])
    Axs,old=finite(p,u)
    old_index={}
    for (S,T),label in old.items():
        key=tuple(0 if z is None else 1+z[0]+F.q*z[1] for z in (S,T))
        old_index[lookup[key]]=label
    results={}
    for trace in sorted(to_test):
        a,b,c,d=trace
        def pt(i,m,n):
            return add(affine(mul(direct(Axs[i][0],Axs[2][0],p),m,p),p),affine(mul(direct(Axs[i][1],Axs[2][1],p),n,p),p),p)
        t=pt(0,a,b),pt(1,c,d)
        moved=tuple(code(F,trans(F,line,fixed)) for line,fixed in zip(ds,t))
        pairs=[(i,j) for i,key in enumerate(zip(*moved)) if (j:=lookup.get(key)) is not None]
        oldpairs=[(old_index[i],old_index[j]) for i,j in pairs if i in old_index and j in old_index]
        results[trace]=(len(pairs),oldpairs)
    return results

def main():
    cand={tuple(map(int,x.split())) for x in Path(__file__).with_name('joint_survivors.tsv').read_text().splitlines()[1:]}
    seen={}
    for p in (43,67,73,79,97,103,109,127,139,151,157,163,181,193):
        m=0
        for u in range(1,p):
            if not seed(p,u):continue
            m+=1
            r=detect(p,u,cand)
            for tr,(n,olds) in r.items():
                if n==len(olds):
                    print('trace',tr,'p,u',p,u,'all',n,'points over Fp² old',sorted(olds),flush=True)
                    seen[tr]=p,u,n;cand.remove(tr)
            if not cand:break
        print('p',p,'tested',m,'open',len(cand),sorted(cand),flush=True)
        if not cand:break
    print('certifying residues',seen,flush=True)

if __name__=='__main__':main()
