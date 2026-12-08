import math,json
import numpy as np
P=(2,3,5,7,11,13,17,19,23)
H=(9,5,3,3,3,3,3,3,3)
M=math.prod(p**h for p,h in zip(P,H))
L=720720
J=2*math.prod(h+1 for h in H)

def crt(rs):return sum(a*(M//m)*pow(M//m,-1,m) for a,m in rs)%M
out=[]
for j in (4,6,10,12,18):
    p0=j+1
    br=[];ar=[];nr=[]
    for p,h in zip(P,H):
        m=p**h
        if p==p0:
            b=0; a=1+p; n=p+p*p
        elif p==7:
            b=next(b for b in range(m) if (pow(b,7,m)+p0)%p==0 and (pow(b,7,m)+p0)%m not in (7,14,21))
            a=1;n=(pow(b,7,m)+p0)%m
        else:
            # Raising to the seventh power is a permutation on units of these components.
            b=pow(-p0,pow(7,-1,(p-1)*p**(h-1)),m);a=1;n=0
        br.append((b,m));ar.append((a,m));nr.append((n,m))
    b=crt(br);A=crt(ar);N=crt(nr);E=b**7+p0
    assert E%L==0 and math.gcd(A,M)==1
    assert (pow(A,E,M)+E-1)%M==N
    # All shifts: for k>J the bound is automatic. Count exact small-prime divisor products.
    tau=np.ones(J,dtype=np.int64)
    for p,h in zip(P,H):
        local=np.ones(J,dtype=np.int64)
        for a in range(1,h+1):
            m=p**a; local[(N-1)%m::m]+=1
        tau*=local
    k=np.arange(1,J+1);bad=k[2*tau>k+2]
    assert not np.any(2*tau[:24]>k[:24]+2)
    out.append({'j':j,'b':str(b),'base_class':str(A),'endpoint_class':str(N),'wheel7_residue':N%343,'first_24_cores':[math.gcd(N-k,M) for k in range(1,25)],'all_shift_failures':bad.tolist(),'maximum_paired_bound':int(2*tau.max())})
print(json.dumps({'M':str(M),'shifts_checked_per_family':J,'families':out},sort_keys=True,separators=(',',':')))
