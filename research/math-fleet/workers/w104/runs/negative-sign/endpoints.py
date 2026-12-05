"""Compute the exact periodic endpoint correction for reciprocal monomials."""
import argparse,json,math

def rem(f,g):
    d=g.bit_length()
    while f.bit_length()>=d: f^=g<<(f.bit_length()-d)
    return f

def divexact(f,g):
    d=g.bit_length(); q=0
    while f.bit_length()>=d:
        i=f.bit_length()-d;q|=1<<i;f^=g<<i
    assert f==0
    return q

def gcd(f,g):
    while g:f,g=g,rem(f,g)
    return f

def squaring_byte(t):
    return sum(1<<(2*i) for i in range(8) if t>>i&1).to_bytes(2,'little')
SQUARE=[squaring_byte(i) for i in range(256)]
def square(a):
    return int.from_bytes(b''.join(SQUARE[b] for b in a.to_bytes((a.bit_length()+7)//8,'little')),'little')

def shifted_power(a):
    j=a;p=0
    while True:
        p|=1<<j
        if not j:return p
        j=(j-1)&a

def endpoint(a):
    u=shifted_power(a)
    f=(1<<a)^u^(u<<a)
    der=sum(1<<(i-1) for i in range(1,2*a+1,2) if f>>i&1)
    sf=gcd(f,der)==1
    c=(a+1)//2
    while c%2==0:c//=2
    assert sf==(gcd((1<<c)^1,shifted_power(c)^1)==1)
    if not sf:return {'a':a,'endpoint_polynomial_squarefree':False,'splitting_degree':None}
    p=f;x=2;k=1;degrees=[]
    while p!=1 and 2*k<=p.bit_length()-1:
        x=rem(square(x),p);g=gcd(p,x^2)
        if g!=1:
            assert (g.bit_length()-1)%k==0
            degrees.extend([k]*((g.bit_length()-1)//k));p=divexact(p,g)
            if p!=1:x=rem(x,p)
        k+=1
    if p!=1:degrees.append(p.bit_length()-1)
    assert sum(degrees)==2*a
    return {'a':a,'endpoint_polynomial_squarefree':True,'splitting_degree':math.lcm(*degrees),'factor_degrees':degrees}

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('limit',type=int,nargs='?',default=129)
    m=parser.parse_args().limit;print(json.dumps([endpoint(a) for a in range(3,m+1,2)],indent=2))
