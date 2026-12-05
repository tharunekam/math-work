"""Check projection arithmetic and the primitive polynomial for GF(2^24)."""
import math

q = 2**24
base, circle = q-1, q+1

def multiply(a,b,poly):
    c=0
    while b:
        if b&1: c^=a
        b>>=1; a<<=1
        if a&q: a^=poly
    return c

def power2(d,poly):
    x=2;v=1
    while d:
        if d&1:v=multiply(v,x,poly)
        x=multiply(x,x,poly);d>>=1
    return v

def projected(r):
    d = base-1+base*((r-base+1)*pow(base,-1,circle)%circle)
    permitted = {(-2**j)%65535 for j in range(16)}
    assert d%base==base-1 and d%circle==r
    return d%65535 in permitted

if __name__=='__main__':
    for low in range(3,300,2):
        poly=q|low
        if power2(base,poly)==1 and all(power2(base//p,poly)!=1 for p in [3,5,7,13,17,241]):
            assert 3**2*5*7*13*17*241==base
            break
    else:raise AssertionError('primitive polynomial not found')
    print(f'primitive low bits {hex(low)}',flush=True)
    # The degree-16 inverse Frobenius shift is 0 or 8 because its projection
    # onto GF(256) is inverse after degree-24 normalization.
    assert [j for j in range(16) if 2**j%255==1]==[0,8]
    assert math.gcd(base,65535)==255 and math.gcd(circle,65535)==257
    assert circle==257*97*673
    slopes=[r for r in range(1,q//2+1) if r%257 in (1,256) and math.gcd(r,circle)==1]
    assert all(projected(r) for r in slopes)
    assert all(projected(r)==(r%257 in (1,256)) for r in range(257))
    print('normalized projected candidates',len(slopes),flush=True)
