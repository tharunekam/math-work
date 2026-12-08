import json, math, numpy as np
L=720720; Q=43286443200; J=1000000
mods=[64,27,25,49,121,169]; small=[17,19,23,43]

def prime(p):
    return p>=2 and all(p%d for d in range(2,math.isqrt(p)+1))
def crt(ms,rs):
    m=math.prod(ms)
    return sum(a*(m//q)*pow(m//q,-1,q) for q,a in zip(ms,rs))%m
P=[d+1 for d in range(1,L+1) if L%d==0 and d+1>13 and prime(d+1)]
assert len(P)==75 and prime(47) and 47 not in P and Q%47
S=Q*math.prod(P); M=Q*math.prod(small); ks=np.arange(1,J+1,dtype=np.int64)
rows=[]
for j in [8,16,24]:
    c=j+1
    br=[min(((pow(b,7,m)+c)%m,b) for b in range(m) if (pow(b,7,m)+c)%math.gcd(L,m)==0)[1] for m in mods]
    bQ=crt(mods,br); eQ=(pow(bQ,7,Q)+c)%Q
    assert eQ%L==0
    v=np.full(J,2,dtype=np.int64)
    for p,a in [(2,6),(3,3),(5,2),(7,2),(11,2),(13,2)]:
        t=np.ones(J,dtype=np.int64)
        for z in range(1,a+1):
            pp=p**z; t[(eQ-1)%pp::pp]+=1
        v*=t
    assert np.all(v<=ks+2)
    choices=[]
    for p in P:
        bad=set((ks[2*v>ks+2]%p).tolist())
        a,b=min(((pow(b,7,p)+c)%p,b) for b in range(p) if (pow(b,7,p)+c+1)%p and (pow(b,7,p)+c)%p not in bad)
        choices.append([p,a,b]); v[(a-1)%p::p]*=2
        assert np.all(v<=ks+2)
    b=crt([Q]+P,[bQ]+[x[2] for x in choices]); E=b**7+c
    assert E%L==0 and E%Q==eQ and all(E%p==a and (E+1)%p for p,a,_ in choices)
    nS=(pow(47,E,S)+E-1)%S
    assert nS%Q==eQ and all(nS%p==a for p,a,_ in choices)
    rows.append(dict(j=j,bQ=bQ,eQ=eQ,b=str(b),nM=str(nS%M),choices=choices,lower=v[:24].tolist(),tested=J,max_lower=int(v.max()),tight=int(np.count_nonzero(v==ks+2))))
print(json.dumps(dict(period=str(S),small_modulus=str(M),rows=rows),separators=(',',':')))
