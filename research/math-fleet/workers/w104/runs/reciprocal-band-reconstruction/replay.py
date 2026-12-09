from math import gcd, isqrt
import json

def v2(x):
    assert x > 0
    return (x & -x).bit_length()-1

def band(h,c):
    q=1<<h; S=q*q-q+1; R=q<<c; T=q+1
    ans=set()
    for m in range(-(2<<c)+1,1<<c):
        for u in range(-(1<<c)+1,1<<c):
            prod=q*(u-m)-u
            P=2*q*(2*u-m)-2*(u+m)
            if not (0<prod<R and 0<P<2*R): continue
            delta=P*P-4*R*prod
            if delta<0:continue
            z=isqrt(delta)
            if z*z!=delta or (P-z)%2:continue
            X,Y=(P-z)//2,(P+z)//2
            if X<=0:continue
            for X,Y in [(X,Y),(Y,X)]:
                l,k=v2(X),v2(Y)
                if k+l!=h+c or not (1<=k<=l<=2*h):continue
                A,B=1<<k,1<<l
                a,b=X//B,Y//A
                if not(0<a<A and 0<b<B):continue
                s,t=(q*q*a)//A,(q*q*b)//B
                if not(0<s<S and 0<t<S):continue
                if (2*T*s*t+s+t)%S:continue
                assert gcd(2*T*s+1,S)==gcd(2*T*t+1,S)==1
                assert v2(s)==2*h-k and v2(t)==2*h-l
                if k==l and s>t:s,t=t,s
                ans.add((s,t))
    return sorted(ans)

def brute(h,C):
    q=1<<h; S=q*q-q+1; T=q+1
    out={c:set() for c in range(2,C+1)}
    for k in range(1,min(2*h,(h+C)//2)+1):
        for a in range(1,1<<k,2):
            s=(q*q*a)>>k
            if s>=S:continue
            den=2*T*s+1
            if gcd(den,S)!=1:continue
            t=(-s*pow(den,-1,S))%S
            l=2*h-v2(t);c=k+l-h
            if c<2:raise AssertionError((h,s,t))
            if l<k or c>C:continue
            out[c].add((min(s,t),max(s,t)) if k==l else (s,t))
    return {c:sorted(v) for c,v in out.items()}

def run():
    result={}
    for h in range(2,26):
        a={c:band(h,c) for c in range(2,7)}
        b=brute(h,6);assert a==b,(h,a,b)
        assert a[2]==[((1<<h)**2//2,((1<<h)**2-(1<<h))//2)]
        if h>=6:assert sum(map(len,a.values()))==1,(h,a)
        result[str(h)]={str(c):[[str(s),str(t)] for s,t in pairs] for c,pairs in a.items()}
    extended={}
    for h in (6,7,8,9,10,11,12,14,16,18,20,22,24,28,32,40,48,64,128,256):
        a={c:band(h,c) for c in range(2,9)}
        extended[str(h)]={str(c):[[str(s),str(t)] for s,t in pairs] for c,pairs in a.items()}
    return {'small_h_crosschecked':result,'extended_exact_bands':extended}
if __name__=='__main__':
    print(json.dumps(run(),indent=2))
