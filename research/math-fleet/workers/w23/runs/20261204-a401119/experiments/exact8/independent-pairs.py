#!/usr/bin/env python3
"""Verify all GF(256) negative witnesses in the canonical fifth-root model."""
import json

def mul16(x, y):
    acc = 0
    while y:
        if y & 1:
            acc ^= x
        x <<= 1
        if x & 16:
            x ^= 0b11111
        y >>= 1
    return acc

def mul(x, y):
    a, b, c, d = x & 15, x >> 4, y & 15, y >> 4
    bd = mul16(b, d)
    return (mul16(a, c) ^ mul16(2, bd)) | ((mul16(a, d) ^ mul16(b, c) ^ bd) << 4)

def power(x, n):
    z = 1
    while n:
        if n & 1:
            z = mul(z, x)
        x = mul(x, x)
        n >>= 1
    return z

def main():
    b, t = 2, 16
    assert power(b,5)==1 and b!=1 and (power(b,4)^power(b,3)^power(b,2)^b^1)==0
    assert (power(t,2)^t)==b and all((power(i,2)^i)!=b for i in range(16))
    assert all(power(x,255)==1 for x in range(1,256))
    rows = []
    for d, output, reps in ((7,52,(32,66,98)), (11,3,(4,24,26)), (43,1,(0,16,24))):
        six = [y for x in reps for y in (x,x^1)]
        assert len(set(six))==6
        assert all(power(x^1,d)^power(x,d)==output for x in six)
        card = sum((power(x^1,d)^power(x,d))==output for x in range(256))
        rows.append(dict(d=d, output=output, six=six, actual_fiber_card=card))
    print(json.dumps(dict(basis="b^i*t^j, bit i+4j; Phi5(b)=0, t^2+t=b", rows=rows), indent=2))

if __name__=="__main__":
    main()
