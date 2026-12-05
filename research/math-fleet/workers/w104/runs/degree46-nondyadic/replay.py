"""Independently replay the exact six original input powers in carryless arithmetic."""
import json

M = 23
Q = 1 << M
MOD = Q | 0x21
D = 17592209113088


def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x & Q:
            x ^= MOD
        y >>= 1
    return z


def powf(x, k):
    z = 1
    while k:
        if k & 1:
            z = mul(z, x)
        x = mul(x, x)
        k >>= 1
    return z


def tmul(x, y):
    mask = Q-1
    a,b = x&mask, x>>M
    c,d = y&mask, y>>M
    ac,bd = mul(a,c),mul(b,d)
    return (ac^bd) | ((mul(a^b,c^d)^ac)<<M)


def power(x,k):
    z=1
    while k:
        if k&1:
            z=tmul(z,x)
        x=tmul(x,x)
        k>>=1
    return z


def derivative(x,k):
    return power(x,k)^power(x^1,k)


inputs = [853487713262,853487713263,1450682257262,1450682257263,1583961835552,1583961835553]

# Rabin's irreducibility test for degree 23, whose only prime divisor is 23.
assert powf(2,1<<23)==2 and MOD&1 and MOD.bit_count()%2==1
assert len(set(inputs))==6 and all(0<=x<Q*Q for x in inputs)
assert (D<<25)%(Q*Q-1)==Q+11
rows = [[x,power(x,D),power(x^1,D)] for x in inputs]
assert all(z^w==12084811 for _,z,w in rows)
assert all(derivative(x,Q+11)==10796446 for x in inputs)
print(json.dumps(dict(base_degree=M,base_modulus=MOD,tower_relation="w^2+w+1",
    packing="low 23 bits a, high 23 bits b, representing a+b*w",first_input_trace=[x>>M for x in inputs[::2]],
    exponent=D,normalized_exponent=Q+11,normalization_frobenius=25,original_output=12084811,
    normalized_output=10796446,inputs=inputs,powers_x_and_x_plus_one=rows),indent=2))
