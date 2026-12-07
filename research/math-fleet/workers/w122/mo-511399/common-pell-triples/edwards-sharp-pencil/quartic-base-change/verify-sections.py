from itertools import product
import sympy as sy

z = sy.symbols("z")
K = sy.QQ.frac_field(z)
s = K.gens[0]

def sections(a,b,c,positive_generators,orders,expected,quarter):
    scale=a*b*c
    roots=[-b*c,-a*c,-a*b]
    A=-sum(roots)
    B=sum(roots[i]*roots[j] for i in range(3) for j in range(i))
    tors=[None]+[(e,0*s) for e in roots]

    def add(P,Q):
        if not P:return Q
        if not Q:return P
        x,y=P;v,w=Q
        if x==v:
            if y+w==0:return None
            m=(3*x*x+2*A*x+B)/(2*y)
        else:m=(w-y)/(v-x)
        n=m*m-A-x-v
        return n,m*(x-n)-y

    def mul(n,P):
        if n<0:return mul(-n,(P[0],-P[1]))
        ans=None
        for j in range(n):ans=add(ans,P)
        return ans

    if quarter:
        H=(0*s,scale)
        assert add(H,H)==tors[3]
        tors.extend([add(H,T) for T in tors])
    ps=[(x*scale,y*scale) for x,y in positive_generators]
    for x,y in ps:
        assert y*y==(x-roots[0])*(x-roots[1])*(x-roots[2])
    ans=set()
    for row in orders:
        P=None
        for n,G in zip(row,ps):P=add(P,mul(n,G))
        for T in tors:
            R=add(P,T)
            if R is not None:
                x=R[0]/scale
                if x.denom.degree()==0:ans.add(x)
    assert ans==set(expected)
    return len(ans)

C=s**4+6*s*s+12
x1=(s*s-1)/12
x2=(s*s+1)*(s*s+5)/12
y1=(s*s+3)*(s*s+2)*s/12
rows=[(m,n) for m,n in product(range(-2,3),repeat=2)
      if (m,n)>=(0,0) and (n==0 or 4*m*m+3*n*n<=12)]
assert len(rows)==7
assert sections(3+0*s,4+0*s,C,[(s*0,1+s*0),(x1,y1)],rows,
                [-1/(3+s*0),-1/(4+s*0),0*s,x1,x2],False)==5

a=2*s*s-2;b=a+1;c=a+b
assert sections(a,b,c,[(1+s*0,2*s*b)],[(0,),(1,),(2,)],
                [s*0,1+s*0],True)==2
v=2*s*s-1
d=(s*s+v*v-1)/(s*s*v*v)
e=2*(s*s-1)/v
k=s*(4*s*s-3)
partner=4*s*s-1
new=((1-e)/(1+e))**2
assert 1-d==e*e and new==1/(4*s*s-3)**2
assert new==(k*k+partner*partner-1)/(k*k*partner*partner)
old=1/s**2
assert (old*(old-d)/(old-1))/(1+e)**2==1/k**2
diag=1/v
assert diag*(diag-d)/(diag-1)==(1-e)**2
print("Verified both finite polynomial lists and both Pell transport identities.")


# Independent terminal origin sieve on the nine all-height destination abscissas.
from math import gcd, isqrt
destinations=[(249359236,1),(5088964,1),(3912484,1),(4403200,1),
              (875301808,1),(1146676528,1),(5950512,1),(218862436,1),
              (21942860873569,400)]
p0,q0=29587,118336
out=set()
counts=[]
for numerator,denominator in destinations:
    ds=sy.divisors(numerator*(numerator-p0*denominator))
    counts.append(len(ds))
    for gap in ds:
        diff=numerator-gap
        if diff%(p0*denominator):continue
        i1=diff//(p0*denominator)
        far=numerator-i1*q0*denominator
        if i1<2 or far<=0:continue
        n2=i1*(numerator-p0*denominator)
        n3=i1*(numerator-q0*denominator)
        if n2%gap or n3%far:continue
        i2,i3=n2//gap,n3//far
        x=gcd(gcd(i1-1,i2-1),i3-1)
        if x<=0:continue
        triple=((i1-1)//x,(i2-1)//x,(i3-1)//x)
        y2=i1*i2*i3
        if isqrt(y2)**2==y2:out.add((*triple,x,isqrt(y2)))
assert counts==[324,108,972,1404,540,2160,1620,243,324]
assert out=={(3,4,29587,702,11087335),(3,4,29587,14,31863),
            (3,4,29587,2465,72931956),(519,688,29587,14,5384847)}
print("Verified the four terminal marks independently from the nine destinations.")
