"""Exact regular-17-gon extension bound for the Erdős 1082(i) continuation.

Take a regular 17-gon of circumradius 1. Write D for its eight positive
squared chord lengths. If a point has squared distances in D to six distinct
vertices, then it is another vertex of the same polygon. In particular there
are at most eleven such possible additional locations for any six anchors.

Among six vertices some three lie in an arc spanning at most five unit
steps. The six sums of adjacent cyclic gaps total 34, so one is at most 5.
Rotate the triple to indices (0, i, j) with 0 < i < j <= 5.

Put theta=2*pi/17, X=2*cos(theta), C_k=2*cos(k*theta), and
S_k=sin(k*theta)/sin(theta). The monic degree-eight relation for X follows
from 1+sum(C_k for k=1,...,8)=0. It is minimal because a primitive 17th
root of unity has degree 16 and is quadratic over the real field Q(X).
The fixed-size integer arrays below represent the power basis of Q(X).
"""
from collections import Counter
from itertools import combinations, product
import json

MODULUS = (1, -4, -10, 10, 15, -6, -7, 1, 1)
DEGREE = len(MODULUS) - 1

def integer(n):
    return (n,) + (0,) * (DEGREE - 1)

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))

def subtract(a,b):
    return tuple(x-y for x,y in zip(a,b))

def multiply(a,b):
    coefficients = [0] * (2*DEGREE-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            coefficients[i+j] += x*y
    for k in range(len(coefficients)-1, DEGREE-1, -1):
        for i,coefficient in enumerate(MODULUS[:-1]):
            coefficients[k-DEGREE+i] -= coefficients[k]*coefficient
    return tuple(coefficients[:DEGREE])

def main():
    zero,one,two = map(integer,(0,1,2))
    x = (0,1) + (0,)*(DEGREE-2)
    cosine = [two,x]
    sine = [zero,one]
    for k in range(2,17):
        cosine.append(subtract(multiply(x,cosine[-1]),cosine[-2]))
        sine.append(subtract(multiply(x,sine[-1]),sine[-2]))
    assert sine[16] == subtract(zero,one) and cosine[16] == x
    relation = one
    for k in range(1,9):
        relation = add(relation,cosine[k])
    assert relation == zero and len(set(cosine[:9])) == 9
    chord = [subtract(two,c) for c in cosine]
    h = subtract(integer(4),multiply(x,x))  # 4*sin(theta)^2
    histogram = Counter()
    attempts = 0
    for i,j in combinations(range(1,6),2):
        # Let (u,v) be the external point and b=2*v*sin(theta).
        # Subtract its squared distance to vertex 0 from that to vertex i.
        # This gives u*chord[i]-b*sine[i] = chord[ri]-chord[r0].
        denominator = subtract(multiply(chord[j],sine[i]),multiply(chord[i],sine[j]))
        assert denominator != zero
        h_den_squared = multiply(h,multiply(denominator,denominator))
        vertices = {
            (multiply(cosine[k],denominator),multiply(multiply(h,sine[k]),denominator))
            for k in range(17)
        }
        valid_for_triple = 0
        for r0,ri,rj in product(range(1,9),repeat=3):
            attempts += 1
            ei,ej = subtract(cosine[r0],cosine[ri]),subtract(cosine[r0],cosine[rj])
            u_num = subtract(multiply(ej,sine[i]),multiply(ei,sine[j]))
            b_num = subtract(multiply(chord[i],ej),multiply(chord[j],ei))
            offset = subtract(u_num,denominator)
            squared = add(multiply(h,multiply(offset,offset)),multiply(b_num,b_num))
            if squared != multiply(chord[r0],h_den_squared):
                continue
            # The two differences and the initial circle imply all three
            # prescribed squared distances exactly. Compare both coordinates.
            assert (add(u_num,u_num),add(b_num,b_num)) in vertices
            valid_for_triple += 1
        assert valid_for_triple == 14
        histogram[valid_for_triple] += 1
    assert attempts == 5120 and histogram == {14:10}
    print(json.dumps({"tested_assignments":attempts,"normalized_triples":10,
        "realizable_triple_assignments":140,"vertices_per_triple":14,
        "maximum_additional_locations_for_six_anchors":11}))

if __name__ == "__main__":
    main()
