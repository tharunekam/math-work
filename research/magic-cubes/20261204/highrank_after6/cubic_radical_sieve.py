"""Find three distinct p-adically simple zeros of each missing third cube.

The certificate uses one prime for each coefficient pair. Denominators have to
be units both at u and u+p modulo p² for the local rational-function proof.
"""
import argparse
from pathlib import Path
from math import gcd
from sympy import primerange


def div(a,b,M):
    return a*pow(b%M,-1,M)%M


def double_roots(a,b,M):
    a3,b3=pow(a,3,M),pow(b,3,M)
    n=pow((a3+b3)%M,-1,M)
    return (b*(2*a3-b3)*n%M,a*(2*b3-a3)*n%M)


def pair(u,M,axes):
    a,b=u,1
    for _ in range(2):a,b=double_roots(a,b,M)
    roots=[(u,1),(a,b)]
    for _ in range(2):a,b=double_roots(a,b,M)
    roots.append((a,b))
    i,j,k=axes
    Ui,Li=roots[i];Uj,Lj=roots[j];_,Lk=roots[k]
    d=(pow(Lj,3,M)-pow(Li,3,M))%M
    if gcd(d,M)!=1:raise ValueError("singular fiber")
    def point(x,y):
        v=div(12*d,x+y,M)
        return v,3*(x-y)*v%M
    return d,(pow(Lk,3,M)-pow(Li,3,M))%M,point(Lj,-Li),point(Uj,-Ui)


def add(P,Q,M):
    if P is None:return Q
    if Q is None:return P
    x,y=P;a,b=Q
    if x==a:
        if (y+b)%M==0:return None
        if y!=b:raise ValueError("coalesced abscissas")
        s=div(3*x*x,2*y,M)
    else:s=div(b-y,a-x,M)
    x2=(s*s-x-a)%M
    return x2,(s*(x-x2)-y)%M


def neg(P,M):
    return None if P is None else (P[0],-P[1]%M)


def multiples(P,M):
    values={0:None}
    for n in range(1,12):
        values[n]=add(values[n-1],P,M)
        values[-n]=neg(values[n],M)
    return values


def value(d,e,T,M):
    if T is None:raise ValueError("pole")
    x,y=T
    z=div(y-36*d,6*x,M)
    return (pow(z,3,M)+e)%M


def at(u,M,m,n,axes):
    d,e,P,Q=pair(u,M,axes)
    def times(k,P):
        if k<0:return neg(times(-k,P),M)
        result=None
        for _ in range(k):result=add(result,P,M)
        return result
    return value(d,e,add(times(m,P),times(n,Q),M),M)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--pair",choices=["14","1_16","4_16"],default="14")
    selected=ap.parse_args().pair
    axes={"14":(0,1,2),"1_16":(0,2,1),"4_16":(1,2,0)}[selected]
    bound=124 if selected=="14" else 10
    suffix="" if selected=="14" else "_"+selected
    out=Path(__file__).with_name("cubic_radical_roots"+suffix+".tsv")
    all_indices={(m,n) for m in range(-11,12) for n in range(-11,12)
                 if m*n and m*m+n*n<=bound}
    unresolved=set(all_indices)
    print("mixed indices",len(unresolved),flush=True)
    rows=[]
    for p in primerange(11,10000):
        if not unresolved:break
        roots={v:[] for v in unresolved}
        for u in range(p):
            try:
                d,e,P,Q=pair(u,p,axes)
                mp,mq=multiples(P,p),multiples(Q,p)
            except ValueError:continue
            solved=[]
            for m,n in unresolved:
                try:
                    f=value(d,e,add(mp[m],mq[n],p),p)
                    if f:continue
                    f0=at(u,p*p,m,n,axes)
                    f1=at(u+p,p*p,m,n,axes)
                    if f0%p or (f1-f0)%p:continue
                    derivative=(f1-f0)//p%p
                    if not derivative:continue
                    roots[m,n].append((u,derivative))
                    if len(roots[m,n])==3:solved.append((m,n))
                except ValueError:continue
            for mn in solved:
                unresolved.remove(mn)
                row=(*mn,int(p),*(j for pair_ in roots[mn] for j in pair_))
                rows.append(row)
            if not unresolved:break
        if any(roots.values()) or p<100:
            print("p",p,"certified cumulative",len(rows),"remaining",len(unresolved),flush=True)
        if p%30 in [1,7]:
            out.write_text("".join(" ".join(map(str,row))+"\n" for row in sorted(rows)))
    out.write_text("".join(" ".join(map(str,row))+"\n" for row in sorted(rows)))
    print("unresolved",sorted(unresolved),flush=True)


if __name__=="__main__":main()
