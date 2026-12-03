"""Independent arithmetic checks for the exceptional fixed-j branch, with Python stdlib."""
from math import factorial


def values(t):
    j=11
    d=t
    h=1
    k=t+3
    for i in range(1,8):
        w=(k+2)*d+3*k+j
        v=(k+1)*w-d
        p=k+1+h
        r=w+1-p
        assert p*r==v
        f=k*k+h*h-(d+1)*h*k+k-(2*d+j-1)*h-d
        assert f==0
        defect=(j*(d+3)-3)*k+(d+j)**2
        product=v*v
        sigma=(p*p+p+1)*(r*r+r+1)
        assert defect==(k+1)*product-k*sigma
        numerator=(k+1)*product-k+1
        assert defect*(product-1)+numerator*(sigma-product)==(product+1)*sigma-2*product
        yield i,k,defect,numerator
        h=(d+1)*k+2*d+j-1-h
        k=(d+1)*h-1-k


def differences(vals):
    return [b-a for a,b in zip(vals,vals[1:])]


# The recurrence gives a priori degree D_i <= 2i.
samples=[list(values(t)) for t in range(15)]
for i in range(1,8):
    delta=[row[i-1][2] for row in samples]
    for step in range(2*i):
        delta=differences(delta)
    coefficient=12 if i==1 else 11
    assert all(a==factorial(2*i)*coefficient for a in delta)
assert all(row[0][2] == 12*t*t+85*t+211 for t,row in enumerate(samples))
print('Exceptional leading coefficients at stages 1–7:',[12]+[11]*6)
for i, prime, t, expected in [(2,3,1,1),(4,7,3,2),(6,3,1,1)]:
    _,_,d,p=list(values(t))[i-1]
    assert d%prime==0 and p%prime==expected
    print('stage',i,'mod',prime,'at',t,':',d%prime,p%prime)
