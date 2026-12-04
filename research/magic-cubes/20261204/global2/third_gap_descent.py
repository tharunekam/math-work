"""Elementary good-local restrictions on a pair of rational 3-isogeny descents."""
from itertools import product
from math import isqrt,prod
from sympy import factorint,primitive_root,sqrt_mod

def decompose(q):
    for r in sqrt_mod(-3,q,all_roots=True):
        a,b=q,int(r)
        while b*b>q:a,b=b,a%b
        v=q-b*b
        if v%3:continue
        y=isqrt(v//3)
        if b*b+3*y*y==q:
            A,B=b+y,2*y
            assert A*A-A*B+B*B==q
            return A,B
    raise ArithmeticError(q)

def linear_kernel(rows,n):
    M=[list(r) for r in rows]
    piv=[]
    for j in range(n):
        h=next((h for h in range(len(piv),len(M)) if M[h][j]%3),None)
        if h is None:continue
        i=len(piv);piv.append(j);M[i],M[h]=M[h],M[i]
        c=pow(M[i][j],-1,3);M[i]=[c*t%3 for t in M[i]]
        for h in range(len(M)):
            if i!=h:
                c=M[h][j];M[h]=[(a-c*b)%3 for a,b in zip(M[h],M[i])]
    free=[j for j in range(n) if j not in piv]
    out=[]
    for sel in product(range(3),repeat=len(free)):
        vec=[0]*n
        for j,b in zip(free,sel):vec[j]=b
        for h,j in enumerate(piv):vec[j]=-sum(c*v for c,v in zip(M[h],vec))%3
        out.append(tuple(vec))
    return out

def rational_descent(factors):
    ps=list(factors);d=prod(q**e for q,e in factors.items());rws=[]
    for i,p in enumerate(ps):
        if p%3!=1:continue
        delta=factors[p];u=d//p**delta
        omega=pow(int(primitive_root(p)),(p-1)//3,p)
        def chi(a):
            v=pow(a%p,(p-1)//3,p)
            return [1,omega,omega*omega%p].index(v)
        rws.append([(-chi(u) if j==i else delta*chi(q))%3 for j,q in enumerate(ps)])
    vs=linear_kernel(rws,len(ps))
    sols=[]
    mods=27
    cubes=set(pow(i,3,mods) for i in range(mods))
    un=set(pow(i,3,mods) for i in range(mods) if i%3)
    for v in vs:
        a=prod(p**e for p,e in zip(ps,v));a2=a*a;da=d*a
        if any((a2*x+y-da*z)%mods==0 and (x in un or y in un or z in un) for x in cubes for y in cubes for z in cubes):
            sols.append(v)
    return len(vs),len(sols),rws

def conjugate(v):return v[0]-v[1],-v[1]

def fp2(p):
    def mult(u,v):
        a,b=u;c,d=v
        return (a*c-b*d)%p,(a*d+b*c-b*d)%p
    def power(u,n):
        t=(1,0)
        if n<0:return power(power(u,p*p-2),-n)
        while n:
            if n&1:t=mult(t,u)
            u=mult(u,u);n//=2
        return t
    return mult,power

def eisenstein_descent(factors):
    ps=list(factors);split=[p for p in ps if p%3==1]
    d=prod(q**e for q,e in factors.items());data={p:decompose(p) for p in split}
    rws=[]
    for p in ps:
        if p==3:continue
        delta=factors[p]
        if p%3==1:
            a,b=data[p];om=-a*pow(b,-1,p)%p
            assert (om*om+om+1)%p==0
            def evaluate(z):return (z[0]+z[1]*om)%p
            def chi(u):return [1,om,om*om%p].index(pow(u%p,(p-1)//3,p))
            sd=(1+2*om)%p
            c0=(24*(d//p**delta)*sd)%p
            coeffs=[delta*chi(om)%3]
            for q in split:
                pi=data[q];barpi=evaluate(conjugate(pi))
                if p==q:
                    a0=pow(barpi,-2,p)
                    coeffs.append((delta*chi(a0)-chi(c0))%3)
                else:
                    a0=evaluate(pi)*pow(barpi,-1,p)
                    coeffs.append(delta*chi(a0)%3)
            rws.append(coeffs)
        else:
            mult,power=fp2(p)
            om=(0,1); om2=mult(om,om);
            def chi(u):return [(1,0),om,om2].index(power(u,(p*p-1)//3))
            co=[chi(om)]
            for q in split:
                pi=data[q];co.append(chi(mult(pi,power(conjugate(pi),-1))))
            rws.append(co)
    vs=linear_kernel(rws,1+len(split))
    return len(vs),rws,vs

def calculate(d):
    fs={int(p):int(e) for p,e in factorint(d).items()}
    a,aa,ra=rational_descent(fs)
    b,rb,k=eisenstein_descent(fs)
    print(d,'prime powers',fs,'rational local kernel counts',a,aa,'Eisenstein kernel',b,'rank cardinal upper',aa*b//3)
    print('rational matrix',ra,'Eisenstein matrix',rb,'remaining Eisenstein vectors',k)

if __name__=='__main__':
    for d in [4340609620482331,1970352794078188457860]:calculate(d)
