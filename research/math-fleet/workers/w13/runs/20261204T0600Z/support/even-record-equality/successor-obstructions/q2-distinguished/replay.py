from math import gcd,isqrt
import json
W=360360; M=2*W*17*5
U=[a for a in range(1,W) if gcd(a,W)==1]
def fixed(a,p,k):
    e=60+(a-1)%60
    B=5460*(p if k==0 else pow(p,k*(60+a%60),W))
    return (2*pow(B,e,W)+2*pow(a,6,W)-2)%W==0
patterns=[(11,0),(2,2),(3,1),(5,1),(7,1),(13,1)]
counts=[sum(fixed(a,p,k) for a in U) for p,k in patterns]
assert counts==[3456,0,0,0,0,1728]
assert all(fixed(a,11,0)==(a%5 in (1,4) and a%11 in (1,10) and pow(a,6,13)==1) for a in U)
assert all(fixed(a,13,1)==(a%10==9 and a%11 in (2,9) and pow(a,6,13)==1) for a in U)
assert not any((pow(4*a,8,11)+pow(a,6,11))%11==1 for a in range(1,11))
free=[[a,b] for a in range(1,11) for b in range(1,11) if (pow(4*b,8,11)+pow(a,6,11))%11==1]
assert free==[[2,5],[2,6],[3,1],[3,10],[8,1],[8,10],[9,5],[9,6]]
def tau(n):
    return sum(1+(i*i!=n) for i in range(1,isqrt(n)+1) if n%i==0)
cap=2*tau(M)-2
rows=[]
for u in (1,2,4,8,9,13,15,16):
    for v in range(0,25,5):
        N=next(2*W*k for k in range(85) if 2*W*k%17==u and 2*W*k%25==v)
        fail=[[j,2*tau(gcd(N-j,M))] for j in range(1,cap) if 2*tau(gcd(N-j,M))>j+2]
        a=next(1+2*W*k for k in range(85) if gcd(1+2*W*k,M)==1 and 2*pow(1+2*W*k,6,17)%17==u and (2*pow(1+2*W*k,6,25)-2)%25==v)
        rows.append([u,v,N,a,fail])
survive=sum(not row[-1] for row in rows)
assert survive==8
print(json.dumps(dict(wheel_units=len(U),fixed_patterns=counts,free_mod11=free,modulus=M,cutoff=cap,rows=rows,surviving_rows=survive,parameter_classes=3456*160,surviving_parameter_classes=survive*13824),separators=(',',':')))
