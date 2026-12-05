from math import isqrt, gcd, comb
from functools import reduce
blocks=[[p for p in range(a,b+1) if p%4==1 and all(p%q for q in range(2,isqrt(p)+1))] for a,b in [(5,13),(29,61),(101,241),(401,997)]]
for R,d,m,t in [(16,145,2,2),(24,145,2,4),(28,257,2,3),(8,29,1,4),(12,65,1,4)]:
    P=[((x+1)//2,(y+1)//2) for x in range(1,2*R+1,2) for y in range(1-2*R,2*R+1,2) if x*x+y*y<=4*R*R]
    good=set()
    for s in range(1,4*R*R+1):
        f=[p for b in blocks for p in b if s%p==0]
        if reduce(lambda a,b:a*b,f,1)>=d and sum(any(s%p==0 for p in b) for b in blocks)>=m: good.add(s)
    N=[0]*len(P)
    for i,(x,y) in enumerate(P):
        for j,(u,v) in enumerate(P):
            if i!=j and (x-u)**2+(y-v)**2 in good and (x+u-1)**2+(y+v-1)**2 in good:
                N[i]|=1<<j
    def bits(b):
        while b:
            q=b&-b; yield q.bit_length()-1; b-=q
    def count(T):
        def rec(C,A,k):
            if C.bit_count()<T or A.bit_count()<k:return 0
            if k==0:return comb(C.bit_count(),T)
            ans=0
            while A.bit_count()>=k:
                i=(A&-A).bit_length()-1;A^=1<<i
                D=C&N[i]
                if D.bit_count()>=T:
                    E=0
                    for j in bits(A):
                        if (D&N[j]).bit_count()>=T:E|=1<<j
                    ans+=rec(D,E,k-1)
            return ans
        return rec((1<<len(P))-1,(1<<len(P))-1,T)
    print(R,d,m,len(P),sum(x.bit_count() for x in N)//2,count(t),count(t+1),flush=True)
