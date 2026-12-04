from fractions import Fraction as F
from math import gcd,lcm,prod,isqrt
import json
import sys


def get_model(v):
    T=(sum((a-1)**2/(a*a-2) for a in v)-1)/sum(1/(a*a-2) for a in v)
    q=[((a-1)**2-T)/(a*a-2) for a in v]
    c=[(T-r)/(r*r) for r in q]
    if min(c)<=0 or len(set(c))<3:
        return None
    d=lcm(*(x.denominator for x in c))
    g=gcd(*(int(x*d) for x in c))
    norm=F(g,d)
    abc=sorted(int(x/norm) for x in c)
    marks=sorted(set(norm*x for x in [4*T]+[1-r for r in q]))
    check={}
    for m in marks:
        z=prod(1+a*m for a in abc)
        assert z>0 and isqrt(z.numerator)**2==z.numerator and isqrt(z.denominator)**2==z.denominator
        if m.denominator==1:
            check[m.numerator]=isqrt(z.numerator)
    return {'abc':abc,'T':str(T),'q':list(map(str,q)),'v':list(map(str,v)),
            'marks':list(map(str,marks)),'integral':check}


if __name__=='__main__':
    result={}
    for line in open(sys.argv[1]):
        r=list(map(int,line.split()))
        v=[F(*r[i:i+2]) for i in range(0,6,2)]
        o=get_model(v)
        if o:
            result[tuple(o['abc'])]=o
    print(json.dumps(list(result.values())))
