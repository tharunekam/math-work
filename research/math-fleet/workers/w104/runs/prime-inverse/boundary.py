"""Check the small prime boundary on every normalized inverse-base power."""
from math import gcd
for p,poly in [(3,0x43),(5,0x409),(7,0x4443)]:
    q=2**p;M=q+1;N=q*q-1
    exp=[];logs=[-1]*(N+1);x=1
    for i in range(N):
        assert logs[x]==-1
        exp.append(x);logs[x]=i;x<<=1
        if x&(N+1):x^=poly
    assert x==1
    nontrivial=[]
    for r in range(1,M):
        if r%3!=1 or gcd(r,M)!=1:continue
        d=q-2+(q-1)*((r-(q-2))*pow(q-1,-1,M)%M)
        val=[0]+[exp[logs[x]*d%N] for x in range(1,N+1)]
        n=sum((val[x]^val[x^1])==1 for x in range(N+1))
        assert n>=4
        if n>4:nontrivial.append((r,d,n))
    print(f'p={p} normalized_slopes_with_more_than_four_identity_inputs={nontrivial}')
