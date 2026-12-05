"""Integer-only finite endpoints for the effective counting theorem."""
from math import isqrt
def ceildiv(a,b):
    return -((-a)//b)
def ceilsqrt(a):
    return isqrt(a-1)+1
def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
def cbrt(a):
    lo,hi=0,1<<(a.bit_length()//3+1)
    while hi>lo+1:
        mid=(hi+lo)//2
        if mid**3<=a:lo=mid
        else:hi=mid
    return lo
def bound(p,fs):
    q=2**p;K=(q+1)//3
    assert prime(p) and all(prime(r) for r in fs)
    k=K;phi=K
    for r in fs:
        assert k%r==0
        while k%r==0:k//=r
        phi=(phi//r)*(r-1)
    assert k==1
    H=cbrt(q)//8
    pairs=ceildiv(q+1-26*ceilsqrt(q),9)-4*(K-phi)
    slopes=ceildiv(pairs-8*H**3,4*ceilsqrt(K))
    invpairs=ceildiv(slopes-2**len(fs),2)
    assert invpairs>0 and 40000*invpairs**2>=q
    print(f'p={p} subgroup_order={K} factors={fs} degree_height_threshold={H} reciprocal_pairs_at_least={invpairs}')
if __name__=='__main__':
    for p,fs in [(13,[2731]),(17,[43691]),(19,[174763]),(23,[2796203]),(29,[59,3033169])]:
        bound(p,fs)
