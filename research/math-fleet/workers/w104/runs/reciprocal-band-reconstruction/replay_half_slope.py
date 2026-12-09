import math, json
from sympy import divisors, factorint

def run():
    rows=[]
    for h in range(6,29):
        q=1<<h; S=q*q-q+1; M=2*q-1; C=(h-2)//2
        pairs=set(); count=0; units=0
        for k in range(1,(h+C)//2+1):
            for a in range(1,1<<k,2):
                s=a<<(2*h-k)
                if s>=S: continue
                count+=1
                d=2*(q+1)*s+1
                if math.gcd(d,S)!=1: continue
                units+=1
                t=(-s*pow(d,-1,S))%S
                if not t: continue
                l=2*h-(t&-t).bit_length()+1
                c=k+l-h
                if 2<=c<=C and k<=l:
                    pairs.add((min(s,t),max(s,t)))
                    if k!=1:
                        assert k==l and k>c,(h,k,l,c,s,t)
        sharp=tuple(sorted((q*q//2,q*(q-1)//2)))
        assert sharp in pairs
        exact=set(); factor_tests=0
        squarefree=[1]
        for p in factorint(M): squarefree += [v*p for v in squarefree]
        for v in squarefree:
            for a0 in divisors(M//v):
                b0=M//v//a0
                if a0>b0: continue
                factor_tests+=1
                if (a0+b0)%6: continue
                z=(a0+b0)//6
                V=z&-z; j=V.bit_length()-1; w=z//V
                c=h-2*j; u=v*w*w
                if not (2<=c<=C and j>=2 and u%8==1 and 9*u>2**(c+1) and 3*u<2**c): continue
                k=(h+c)//2
                a=v*w*a0; b=v*w*b0
                if not (a<2**k and b<2**k): continue
                s=a<<(2*h-k); t=b<<(2*h-k)
                if not (0<s<S and 0<t<S): continue
                assert (2*(q+1)*s*t+s+t)%S==0
                exact.add(tuple(sorted((s,t))))
        assert pairs-{sharp}==exact,(h,pairs,exact)
        rows.append(dict(h=h,cap=C,candidates=count,units=units,divisor_pairs=factor_tests,nonsharp_pairs=sorted(exact)))
    print(json.dumps({'rows':rows,'total_candidates':sum(r['candidates'] for r in rows),'total_units':sum(r['units'] for r in rows),'total_divisor_pairs':sum(r['divisor_pairs'] for r in rows)},indent=2))
if __name__=='__main__':run()
