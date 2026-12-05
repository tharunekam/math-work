"""Check the quartic square brackets and the pinned Cremona integral-point row."""
from hashlib import sha256
from math import isqrt
from urllib.request import urlopen
from sympy import symbols,expand
t,u,v=symbols('t u v')
N=16*t*t+18*t+3;F=256*t**4+576*t**3+448*t*t+144*t+17
assert expand(F-N*N)==28*t*t+36*t+8 and expand((N+1)**2-F)==4*t*t-1
N=16*t*t+16*t+2;F=256*t**4+512*t**3+320*t*t+68*t+5
assert expand(F-N*N)==4*t+1 and expand((N+1)**2-F)==32*t*t+28*t+4
s=8*t+7;G=64*t**3+104*t*t+48*t+7
assert expand(8*G-s**3+8*s*s-13*s-14)==0
X=98*u*u-37;Y=392*v
assert expand(X**3-X*X-1633*X+30017-Y*Y-98**2*(98*u**6-112*u**4+26*u*u+4-16*v*v))==0
url='https://raw.githubusercontent.com/JohnCremona/ecdata/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/intpts/intpts.70000-79999'
expected=b'78400bx1 [0,-1,0,-1633,30017] [-37,-19,13,23,61]'
h=sha256();rows=[]
with urlopen(url,timeout=30) as data:
    for line in data:
        h.update(line)
        if line.startswith(b'78400bx1 '):rows.append(line.strip())
assert rows==[expected] and h.hexdigest()=='972f1b3f79fa16586dc0d863be2b8999c42280ab585b66cbd6de3826e7c42999'
for X in [-37,-19,13,23,61]:
    ysq=X**3-X**2-1633*X+30017
    assert isqrt(ysq)**2==ysq
assert max([-37,-19,13,23,61])==98-37
print('quartic identities, original Cremona row and SHA-256 verified')
