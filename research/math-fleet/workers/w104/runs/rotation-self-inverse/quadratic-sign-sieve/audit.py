from math import prod,gcd
from itertools import product
import sympy as s
F={67:[193707721,761838257287],71:[228479,48544121,212885833],73:[439,2298041,9361973132609],79:[2687,202029703,1113491139767],81:[7,73,2593,262657,71119,97685839],87:[7,233,1103,2089,4177,9857737155463],91:[127,911,8191,112901153,23140471537],95:[31,191,524287,420778751,30327152671]}
T={67:[3,7327657,6713103182899],71:[3,56409643,13952598148481],73:[3,1753,1795918038741070627],79:[3,201487636602438195784363],81:[243,19,163,135433,87211,272010961],87:[9,59,3033169,96076791871613611],91:[3,43,2731,224771,1210483,25829691707],95:[3,11,2281,174763,3011347479614249131]}
D={71:[228479,48544121],73:[439,2298041],79:[2687],81:[2593,71119],87:[4177],91:[911],95:[191]}
cert={2}
def prime(p):
    if p in cert:return
    fs=s.factorint(p-1)
    assert prod(int(r)**int(e) for r,e in fs.items())==p-1
    for r,e in fs.items():
        assert 2<=r<p and e>=1
        prime(int(r))
    a=2
    while a<p and not (pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//int(r),p)-1,p)==1 for r in fs)):a+=1
    assert a<p
    cert.add(p)
def sub(xs):return sorted(prod(x for x,b in zip(xs,bits) if b) for bits in product([0,1],repeat=len(xs)))
def verify():
    total=[0]*5;unresolved=0
    for m,f in F.items():
        q=2**m
        for vals,target in [(f,q-1),(T[m],q+1)]:
            assert prod(vals)==target
            assert all(gcd(x,y)==1 for i,x in enumerate(vals) for y in vals[:i])
            for x in vals:
                fs=s.factorint(x);assert len(fs)==1
                p,e=next(iter(fs.items()));assert int(p)**int(e)==x
                prime(int(p))
        ds=[k for k in range(3,m) if m%k==0]
        rem=[a for a in sub(f) if a>1 and all(gcd(a,2**k-1)==1 for k in ds) and a<=3*((q-1)//a)-2 and a not in D.get(m,[])]
        unresolved+=len(rem); counts=[0]*5; survivors=[]
        for a in rem:
            b=(q-1)//a
            for c in sub(T[m]):
                t=(q+1)//c;counts[0]+=1
                if a+c+t-2>3*b:counts[1]+=1
                elif a*c>3*b*t:counts[2]+=1
                elif any(gcd(c,2**k+1) not in (1,2**k+1) for k in ds):counts[3]+=1
                else:counts[4]+=1;survivors.append((a,c))
        print(m,rem,counts,survivors)
        total=[a+b for a,b in zip(total,counts)]
    assert unresolved==18 and total==[628,456,6,123,43]
    print("verified primes including 2",len(cert),"TOTAL",total)
if __name__=="__main__":verify()
