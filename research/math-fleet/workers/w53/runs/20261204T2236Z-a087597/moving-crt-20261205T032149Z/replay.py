"""Independent whole-word replay using the complementary CRT orientation."""
import sys, math
sys.set_int_max_str_digits(0)
count=0
hits=[]
for k in range(1,501):
    t=10**k
    p=2**(k+1)
    q=5**k
    # s is divisible by q and s+1 is divisible by p.
    s=q*((-pow(q,-1,p))%p)
    for r in (0,2*t-1,s,2*t-1-s):
        for n in range(r,32*t+1,2*t):
            if n==0: continue
            m=n*(n+1)//2
            assert m%t==0
            ds=str(m)
            d=0
            for a,b in zip(ds,ds[1:]):
                d=10*d+abs(int(a)-int(b))
            z=math.isqrt(8*d+1)
            count+=1
            if z*z==8*d+1:
                hits.append((k,n,m,d,(z-1)//2))
print(count)
print(sorted(hits))
