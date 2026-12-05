"""Independently expand the 10x10 Sylvester determinant over GF(2)[T,b]."""
import json
from math import comb
from pathlib import Path

# A bit at 32*i+j denotes T^i b^j. Each Sylvester determinant term has at
# most ten b factors, hence products here never cross the 32-bit boundary.
one=1
t=1<<32
b=1<<1

def times(x,y):
    z=0
    while y:
        bit=y&-y
        z^=x<<(bit.bit_length()-1)
        y^=bit
    return z

def power(x,k):
    value=1
    for _ in range(k):value=times(value,x)
    return value

def original(c):
    # Ascending powers of z in c z^5 + z^3 + T(z^3+z^2) +
    # T^2 z + T^3(z^2+z+1).
    t2,t3=power(t,2),power(t,3)
    return [t3,t2^t3,t^t3,one^t,0,c]

def translate(f,h):
    result=[0]*len(f)
    for j,c in enumerate(f):
        for k in range(j+1):
            if comb(j,k)%2:result[k]^=times(c,power(h,j-k))
    return result

f=original(b)
g=translate(original(b^one),power(t,2)^t)
matrix=[]
for poly in (f,g):
    for shift in range(5):matrix.append([0]*shift+list(reversed(poly))+[0]*(4-shift))
partial={0:one}
for row in matrix:
    new={}
    for selected,val in partial.items():
        for col,entry in enumerate(row):
            mask=1<<col
            if entry and not selected&mask:
                key=selected|mask
                new[key]=new.get(key,0)^times(val,entry)
    partial=new
det=partial[(1<<10)-1]
j=json.loads(Path(__file__).with_name('resultant.json').read_text())
expected=0
for i,exponents in j['nonzero_powers_of_b_squared_plus_b_by_t_degree'].items():
    for e in exponents:
        expected^=times(power(t,9+int(i)),power(power(b,2)^b,e))
assert det==expected
degrees={k//32 for k in range(det.bit_length()) if det>>k&1}
assert (min(degrees),max(degrees))==(9,50)
print('Exact Sylvester determinant agrees in GF(2)[T,b]; removing T^9 leaves degree 41.')
