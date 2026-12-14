from collections import defaultdict
from itertools import product
from math import gcd,isqrt,prod

def norm(z):
    x,y=z
    return ((2*x-y)**2+3*y*y)//4

def replay():
    total=[0]*6; rows=[]
    for ps in ((7,), (13,), (7,13), (7,13,109), (7,13,109,2413)):
        q=prod(ps); a=[0,0]
        for p in ps:
            r=next(i for i in range(p) if (i*i+i+1)%p==0); s=(-1-r)%p
            y=(-2*pow(s-r,-1,p))%p; x=(-r*y)%p
            for k,z in enumerate((x,y)):
                a[k]=(a[k]+z*(q//p)*pow(q//p,-1,p))%q
        a=[x-q if x>q//2 else x for x in a]
        v=(2-q*q,3*q-q*q); u=(2*q*q-q,q*q-2*q); w=(2*q*q-2*q,q*q-4*q)
        for t in (2,3,5,8,12):
            for mode in ('square','hex'):
                ij=list(product(range(t),repeat=2)) if mode=='square' else sorted(product(range(-t,t+1),repeat=2),key=lambda z:(max(abs(z[0]),abs(z[1]),abs(sum(z))),*z))[:t*t]
                A=[tuple(a[k]+i*u[k]+j*w[k] for k in range(2)) for i,j in ij]
                B=[tuple(z[k]+v[k] for k in range(2)) for z in A]
                for aug in (False,True):
                    X=A+([(0,0),(q,0),(0,q)] if aug else []); Y=B+([(2*q,0),(0,2*q),(q,q)] if aug else [])
                    assert len(set(X+Y))==len(X)+len(Y)
                    graphs=defaultdict(list)
                    for a0,b0 in product(X,Y):
                        d=(b0[0]-a0[0],b0[1]-a0[1]); l=norm(d)
                        assert l>0
                        graphs[l].append((a0,b0,d))
                    strong=0; active=[sum(len(es) for l,es in graphs.items() if l%p==0) for p in ps]
                    for es in graphs.values():
                        m,n,k=map(len,(set(e[0] for e in es),set(e[1] for e in es),set(e[2] for e in es)))
                        if k>=3:
                            h=k*k*max(m,n); c=isqrt(h); c+=c*c<h
                            cap=(k*(m+n)-c)//2
                            assert len(es)<=cap
                            strong+=cap<k*min(m,n)
                    if not aug:
                        D={(i2-i,j2-j) for (i,j),(i2,j2) in product(ij,repeat=2)}
                        fps=defaultdict(int)
                        for i,j in D:
                            s=i+j; b=i+2*j
                            fp=(s*(s-1),-b*(s-1),b*b-3*b+2*s); fps[fp]+=1
                        assert max(fps.values())<=3
                        if q>50*max(max(abs(i),abs(j)) for i,j in D)**2:
                            assert len(fps)==len(graphs)
                        if mode=='square': assert len(fps)==4*(t-1)**2+(t-1)+2
                    primitive=gcd(*graphs)==1
                    total[0]+=len(X)*len(Y); total[1]+=len(graphs); total[2]+=strong; total[3]+=primitive and all(0<e<len(X)*len(Y) for e in active); total[4]+=1; total[5]+=len(graphs[norm(v)])
                    rows.append((q,t,mode,aug,len(graphs),len(graphs[norm(v)]),strong,primitive,active))
    return total,rows

if __name__=='__main__':
    import json
    total,rows=replay(); print(json.dumps({'total':total,'rows':rows}))
