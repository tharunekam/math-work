from itertools import product

# All symmetric unital bilinear products on F_3^3 with identity e0.
V = list(product(range(3), repeat=3))
zero = (0,0,0)
e = [(1,0,0),(0,1,0),(0,0,1)]
P = [v for v in V if v != zero and next(x for x in v if x) == 1]

def add(a,b):
    return tuple((x+y)%3 for x,y in zip(a,b))

def neg(a):
    return tuple(-x%3 for x in a)

def mul(a,b,M):
    return tuple(sum(a[i]*b[j]*M[i][j][k] for i in range(3) for j in range(3))%3 for k in range(3))

def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%3

checked = division = 0
for a,b,c in product(V, repeat=3):
    M = [[e[0],e[1],e[2]],[e[1],a,b],[e[2],b,c]]
    checked += 1
    if any(not det(*(mul(u,v,M) for v in e)) for u in P):
        continue
    division += 1
    squares = {mul(u,u,M) for u in P}
    assert len(squares)==13 and zero not in squares
    assert squares.isdisjoint({neg(s) for s in squares})
    assert squares | {neg(s) for s in squares} == set(V)-{zero}
print('unital symmetric tensors', checked, 'division tensors', division, 'square partition verified')
assert checked==19683 and division>0

# Fixed sets of an order-three linear automorphism, using N^3=0.
for d in range(3,7):
    v=3**d
    if (v-3)%24:
        print(d, 'excluded: planes per line')
        continue
    t=(v-3)//24
    if (v-1)*t%26:
        print(d, 'excluded: planes per point')
        continue
    print(d, 'survives',t,(v-1)*t//26)
assert [d for d in range(3,7) if (3**d-3)%24==0 and (3**d-1)*((3**d-3)//24)%26==0]==[3]
parts=[(a,b,c) for a,b,c in product(range(8),repeat=3) if a+2*b+3*c==7 and a+b+c==3]
assert parts==[(0,2,1),(1,0,2)]
print('Jordan block multiplicities (size 1,2,3)',parts)
assert 2160%27==0 and 2160%81!=0
print('Burnside group order divides 27 (3-part of 2160)')
