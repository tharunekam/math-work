"""Independent exact certificate verifier. Run beside maps.json and reduced-certificate.json."""
import json
from math import isqrt
from pathlib import Path

root = Path(__file__).resolve().parent
original = json.loads((root/"maps.json").read_text())
record = json.loads((root/"reduced-certificate.json").read_text())
j = 26069
t = 6*j
ea, eb = -t*t, t**3*(210768-2*j**3+2*j)
zero = (0,0,0)


def mul(x,y):
    out = [0]*5
    for i in range(3):
        for k in range(3): out[i+k] += x[i]*y[k]
    # theta^3 = -ea*theta-eb.
    for k in [4,3]:
        out[k-2] -= ea*out[k]
        out[k-3] -= eb*out[k]
    return tuple(out[:3])


def add(x,y): return tuple(a+b for a,b in zip(x,y))
def scale(k,x): return tuple(k*a for a in x)
def ev(f,x,y): return sum(k*x**i*y**(4-i) for i,k in enumerate(f))


def check_kummer(f,g):
    # H = G-theta*F. Its leading coefficient supplies the square class.
    h = [(y,-x,0) for x,y in zip(f,g)]
    a, b, c = h[4],h[3],h[2]
    assert a != zero
    a2 = mul(a,a)
    q = [add(scale(4,mul(a,c)),scale(-1,mul(b,b))), scale(4,mul(a,b)),scale(8,a2)]
    square = [zero]*5
    for i in range(3):
        for k in range(3):
            square[i+k] = add(square[i+k],mul(q[i],q[k]))
    assert square == [scale(64,mul(mul(a,a2),v)) for v in h]


arrays = []
for src, row, test in zip(original,record['covers'],record['mod8'],strict=True):
    i, of, og, ob = src
    assert i == row['i'] == test[0]
    f,g = list(map(int,row['F'])),list(map(int,row['G']))
    a,b,c,d = map(int,row['M'])
    scale2 = int(row['square'])
    assert a*d-b*c != 0 and scale2 > 0 and isqrt(scale2)**2 == scale2
    assert row['B'] == '1'
    # Both identities are homogeneous quartics and are checked in five distinct arguments.
    for x in [-2,-1,0,1,2]:
        s,v = a*x+b,c*x+d
        assert ev(of,s,v) == scale2*ev(f,x,1)
        assert ev(og,s,v) == scale2*ob*ev(g,x,1)
    check_kummer(f,g)
    arrays.append((f,g))
    assert test[1] == [x%8 for x in f]
    assert test[2] == [x%8 for x in g]
    n = sq = passed = zerozero = 0
    for s in range(8):
        for v in range(8):
            if (s|v) & 1 == 0: continue
            n += 1
            u, w = ev(f,s,v)%8, ev(g,s,v)%8
            if u in (0,1,4):
                sq += 1
                if w in (2*u%8,6*u%8): passed += 1
            if u == w == 0: zerozero += 1
    assert [n,sq,passed,zerozero] == test[3:]
    assert n == 48 and passed == zerozero == 0

signs = []
for row in record['characters']:
    p,z = row['p'],row['theta']
    assert all(p%d for d in range(2,isqrt(p)+1))
    assert (z**3+ea*z+eb)%p == 0 and (3*z*z+ea)%p
    residues = [(g[4]-z*f[4])%p for f,g in arrays]
    chars = [int(not any(s*s%p==w for s in range(p))) for w in residues]
    assert 0 not in residues and residues == row['values'] and chars == row['chi']
    assert all(chars[i-1] == ((i & row['mask']).bit_count()%2) for i in range(1,8))
    signs.append(chars)
columns = {(False,False,False)} | set(zip(*signs))
assert len(columns) == 8
# Independently retain genuine locally odd input in the elliptic curve.
z = 398481
c = 210768-2*j**3+2*j
assert c%16 == 0 and z%2 == 1 and (z**3-z-c)%(2**20) == 0
print("7 nonsingular projective changes and 14 quartic transfer identities verified")
print("7 Kummer square identities verified in Q[theta]/(theta^3+a*theta+b)")
print("336 primitive rows mod 8; 0 odd-abscissa models; 0 ambiguous zero/zero rows")
print("3 degree-one prime characters have 8 distinct signatures, including the neutral class")
print("odd 2-adic positive control retained (r=0, z=398481 modulo 2^20)")
