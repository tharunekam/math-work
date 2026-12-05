"""Independently test the consecutive rational spectrum on binary fields.

Use three distinct computations: inertia at infinity, factorization parity of
a generic folded fibre over F8, and full direct derivative counts.
"""
import json
import math


def binary_polynomial(j):
    # S_j(Z)^2 = (w^j+w^-j)/Z, where Z=w+w^-1.
    before, current = 0, 2
    for _ in range(1, j):
        before, current = current, (current << 1) ^ before
    quotient = current >> 1
    assert all(not (quotient >> i) & 1 for i in range(1, quotient.bit_length(), 2))
    return sum(((quotient >> (2*i)) & 1) << i for i in range((quotient.bit_length()+1)//2))


def binary_product(x, z):
    answer = 0
    while z:
        if z & 1:
            answer ^= x
        x <<= 1
        z >>= 1
    return answer


def binary_power(x, n):
    v = 1
    while n:
        if n & 1:
            v = binary_product(v, x)
        x = binary_product(x, x)
        n >>= 1
    return v


def field_mul(x, z, modulus):
    v = binary_product(x, z)
    while v.bit_length() >= modulus.bit_length():
        v ^= modulus << (v.bit_length() - modulus.bit_length())
    return v


def sign_at_poles(a, b):
    k = (b-1)//2
    centers = [min(2*i % b, -2*i % b) for i in range(1,k+1)]
    inversions = sum(x > y for i,x in enumerate(centers) for y in centers[i+1:])
    return (inversions+k*int(a%8 in (3,5)))%2


def specialized_sign(a, b):
    # F(T)=alpha in F8, where alpha is a root of X^3+X+1.
    # This is good reduction because the branch set is {0, 1, infinity}.
    deg = a*((b-1)//2)
    p = binary_power(binary_polynomial(a),b) << 1
    q = binary_power(binary_polynomial(b),a)
    mul = [[field_mul(x,z,0b1011) for z in range(8)] for x in range(8)]
    inv = [0] + [next(z for z in range(1,8) if mul[x][z]==1) for x in range(1,8)]
    coeff = [((p>>i)&1) ^ (2*((q>>i)&1)) for i in range(deg+1)]
    f = [mul[c][inv[coeff[-1]]] for c in coeff[:-1]]
    # Kernel dimension of v -> v^8-v on F8[T]/f is the factor count.
    mat = [[0]*deg for _ in range(deg)]
    v = [1] + [0]*(deg-1)
    for j in range(deg):
        for i,c in enumerate(v):
            mat[i][j] = c
        mat[j][j] ^= 1
        for _ in range(8):
            top = v[-1]
            v = [0]+v[:-1]
            if top:
                v = [c ^ mul[top][z] for c,z in zip(v,f)]
    rank = 0
    for col in range(deg):
        pivot = next((i for i in range(rank,deg) if mat[i][col]),None)
        if pivot is None:
            continue
        mat[rank],mat[pivot] = mat[pivot],mat[rank]
        row = [mul[x][inv[mat[rank][col]]] for x in mat[rank]]
        for i in range(rank+1,deg):
            scale = mat[i][col]
            if scale:
                mat[i] = [x ^ mul[scale][y] for x,y in zip(mat[i],row)]
        rank += 1
    # Sign of permutation = (-1)^(degree - number of cycles).
    return rank%2


MODULI = [0,0b11,0b111,0b1011,0b10011,0b100101,0b1000011,
          0b10000011,0x11d,0x211,0x409,0x805]


def field_log_tables(m):
    order = 2**m-1
    for g in range(1,order+1):
        values = [1]
        while len(values) <= order:
            v = field_mul(values[-1],g,MODULI[m])
            if v == 1:
                break
            values.append(v)
        if len(values) == order and len(set(values)) == order:
            return values, {v:i for i,v in enumerate(values)}
    raise AssertionError("missing primitive element")


def main():
    tables = {m:field_log_tables(m) for m in range(2,12)}
    rows=[]
    for a in range(3,20,2):
        b=a+2
        degree=a*((b-1)//2)
        sign=sign_at_poles(a,b)
        assert specialized_sign(a,b)==sign
        trials=[]
        for m,(exp,log) in tables.items():
            n=len(exp)
            if math.gcd(b,n)>1:
                continue
            d=a*pow(b,-1,n)%n
            powers=[0]+[exp[d*log[x]%n] for x in range(1,n+1)]
            counts=[0]*(n+1)
            for x,px in enumerate(powers):
                counts[px^powers[x^1]]+=1
            bound=2*degree-4*((m%2)*sign)
            assert max(counts)<=bound
            trials.append(dict(m=m,exponent=d,unit=math.gcd(a,n)==1,
                               observed=max(counts),eventual=bound))
        rows.append(dict(a=a,b=b,tag_degree=degree,odd_sign=sign,trials=trials))
    print(json.dumps(rows,indent=2))


if __name__=="__main__":
    main()
