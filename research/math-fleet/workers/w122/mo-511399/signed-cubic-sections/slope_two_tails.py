"""Reduce both conjugate tail equations to univariate integer polynomial identities."""
from flint import fmpq_poly as Poly
from eliminate_conic_tails import P,Q,R,l


def reduce_to_slope(poly):
    # h=l²/m² and y=m². Divide by the automatically nonzero lowest power of y.
    terms=poly.to_dict()
    assert all(a%2==0 and b%2==0 for (a,b) in terms)
    least=min((a+b)//2 for a,b in terms)
    grouped={}
    for (a,b),c in terms.items():
        power=(a+b)//2-least
        p=grouped.setdefault(power,Poly([]))
        p[a//2]=p[a//2]+c
    return [grouped[k] for k in range(max(grouped)+1)]


def pseudo_linear(f,g):
    C,B,A=f
    d,c,b,a=g
    # A*g - a*y*f has degree two. Cancel that quadratic again.
    s=b*A-a*B
    return (A*A*d-s*C,A*(A*c-a*C)-s*B)


f=reduce_to_slope(P)
q=reduce_to_slope(Q//l)
r=reduce_to_slope(R)
a,b=pseudo_linear(f,q);c,d=pseudo_linear(f,r)
C,B,A=f
cross=a*d-b*c
eq1=A*a*a-B*a*b+C*b*b
eq2=A*c*c-B*c*d+C*d*d
common=cross.gcd(eq1).gcd(eq2)
if __name__ == '__main__':
    import json
    expected=(Poly([0,1])-9)*Poly([1089,330,5])**2*(Poly([0,1])-33)**8/25
    assert common==expected
    def at_h(n):
        pp=Poly([a(n) for a in f])
        qq=Poly([a(n) for a in r])
        return str(pp.gcd(qq))
    print(json.dumps(dict(gcd=str(common),factors=str(common.factor()),
                          at_zero=at_h(0),at_nine=at_h(9),
                          at_thirty_three=list(map(str,[a(33) for a in f]))),indent=2))
