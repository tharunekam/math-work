from math import isqrt
from pathlib import Path
SPREAD=[sum(((b>>i)&1)<<(2*i) for i in range(8)) for b in range(256)]
def prime(n):return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def low_for_prime(m):
    assert prime(m)
    mask=(1<<m)-1
    for low in range(3,1<<22,2):
        if low.bit_count()%2:continue
        powers=[i for i in range(low.bit_length()) if low>>i&1]
        z=2
        for _ in range(m):
            data=z.to_bytes((m+7)//8,'little')
            z=int.from_bytes(b''.join(SPREAD[x].to_bytes(2,'little') for x in data),'little')
            while z>>m:
                top=z>>m;z&=mask
                for i in powers:z^=top<<i
        if z==2:return low
    raise RuntimeError(m)
if __name__=='__main__':
    for n in range(93,231,2):
        if prime(n):print(n,low_for_prime(n),flush=True)
