"""Check the exact integer optimization independently by enumerating the smaller factor."""
from math import isqrt

def direct(k):
    # If (k+1)*a exceeds a known objective, that candidate cannot improve it.
    baseline = (k+1)*k+k*(k+2)
    target = k*(k+1)+1
    return 2*k*(k+1)+1+min((k+1)*a + k*((target+a-1)//a) for a in range(1,baseline//(k+1)+1))

for k in range(1,256):
    predicted = 4*k*k+5*k+2-isqrt(k)
    assert direct(k)==predicted
    u=2*k+1-isqrt(k)
    v=2*k+2+isqrt(k)
    assert (k+1)*u+k*v+1==predicted<=u*v
print('All 255 adjacent-block optimizations and equality configurations verified.')
