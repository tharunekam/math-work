import math,json
W=360360; L=720720
def prime(n):
    return n>=2 and all(n%i for i in range(2,math.isqrt(n)+1))
def tau(n):
    return sum(1+(i*i!=n) for i in range(1,math.isqrt(n)+1) if n%i==0)
P=[k+1 for k in range(1,L+1) if L%k==0 and k+1>13 and prime(k+1)]
S=[j for j in range(1,4*tau(W)) if 4*tau(math.gcd(W,j))>j+2]
assert all(W%j==0 for j in S)
assert len(P)==75 and max(P)==180181
T=math.prod(p-1 for p in P)
rows=[]
for d in range(1,17):
    poly=[1]+[0]*d
    no_double=1
    for p in P:
        R={j%p for j in S}; c=[0]*4
        for ell in range(1,p):
            x=pow(ell,d,p)
            c[int((x-1)%p in R)+2*int((x-2)%p in R)]+=1
        no_double*=sum(c[:3])
        poly=[(c[0]+c[2])*poly[k]+(c[1]*poly[k-1] if k else 0) for k in range(d+1)]
    survive=sum(poly)
    rows.append([d,str(T),str(T-no_double),str(no_double-survive),str(survive)])
e=34594561
assert prime(e) and (e-1)%L==0 and e%17==3
assert [(pow(b,e-1,17)+e-2)%17 for b in [17,29]]==[1,2]
assert all((pow(b,e-1,W)+e-2)%W==0 for b in [17,29])
print(json.dumps({'P':P,'S':S,'rows':rows,'seed':e},separators=(',',':')))
