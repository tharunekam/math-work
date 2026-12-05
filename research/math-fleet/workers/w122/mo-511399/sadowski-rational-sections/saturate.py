"""Rule out divisibility in the function-field section lattice by explicit finite-group reductions."""
from pell_surface import P,T,A,B,C,t,K
from itertools import product
from sympy import primerange
import json
O=None
def v(r,a,p):
    def f(poly):return sum(int(q.numerator)*pow(int(q.denominator),-1,p)*pow(a,e,p) for (e,),q in poly.items())%p
    r=K(r)
    return f(r.numer)*pow(f(r.denom),-1,p)%p
def certify(l):
    cases={(i,j,k,r) for i,j,k in product(range(l),repeat=3) for r in (range(4) if l==2 else (0,)) if i or j or k}
    trace=[]
    for p in primerange(5,102):
        for a in range(p):
            try:
                A0,B0,C0=[v(h,a,p) for h in (A,B,C)]
                coeff=(B0,A0*C0%p,A0*A0%p)
                ps=[(A0*v(x,a,p)%p,A0*v(y,a,p)%p) for x,y in P[:3]]
                ts=[None]+[(A0*v(x,a,p)%p,0) for x,y in T[1:]]
            except ValueError:continue
            if not A0 or len(set(ts))<4:continue
            b,c,d=coeff
            def add(z,w):
                if z is None:return w
                if w is None:return z
                x,y=z;X,Y=w
                if x==X:
                    if (y+Y)%p==0:return None
                    m=(3*x*x+2*b*x+c)*pow(2*y,-1,p)%p
                else:m=(Y-y)*pow(X-x,-1,p)%p
                x3=(m*m-b-x-X)%p
                return x3,(-y+m*(x-x3))%p
            def mult(z,i):
                r=None
                for _ in range(i):r=add(r,z)
                return r
            E={None}|{(x,y) for x in range(p) for y in range(p) if (y*y-((x+b)*x+c)*x-d)%p==0}
            assert all(h in E for h in ps+ts)
            img={mult(h,l) for h in E}
            kept=set()
            for i,j,k,r in cases:
                h=add(add(mult(ps[0],i),mult(ps[1],j)),add(mult(ps[2],k),ts[r]))
                if h in img:kept.add((i,j,k,r))
            if kept!=cases:
                trace.append(dict(p=int(p),z=a,model=coeff,point_count=len(E),multiplication_image=len(img),before=len(cases),after=len(kept)))
            cases=kept
            if not cases:return trace
    raise ValueError(cases)
if __name__=='__main__':
    print(json.dumps({l:certify(l) for l in (2,3)},indent=2))
