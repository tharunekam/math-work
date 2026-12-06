from math import gcd
F=[0,1]
for _ in range(511): F.append(F[-1]+F[-2])
L=[2,1]
for _ in range(511): L.append(L[-1]+L[-2])
i=sum(1 for m in range(2,257) for n in range(2,m) if (m-n)%4==0 and F[m]-F[n]==F[(m-n)//2]*L[(m+n)//2]); assert i==8001
s=sum(gcd(F[m],F[n])==F[gcd(m,n)] for m in range(1,129) for n in range(1,129)); assert s==16384
r=0
for q in range(2,513):
    zs=[j for j in range(1,513) if F[j]%q==0]
    if zs: assert zs==list(range(zs[0],513,zs[0]))
    r+=512
for K in range(2,257):
    e=K//3; o=K-1-e
    odd=sum((F[s]+F[t]**2)%2==0 and (F[s]%2 or F[t]%2) for s in range(2,K+1) for t in range(2,K+1))
    even=sum((F[s]+F[t]**2)%2==1 for s in range(2,K+1) for t in range(2,K+1))
    assert odd==o*o and even==2*e*o
print(dict(identities=i,strong=s,rank_window_checks=r,paritychecks=255,exact_pair_parity=True))
