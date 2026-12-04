from fractions import Fraction as F
from pathlib import Path
from math import lcm
from hashlib import sha256
import sys
path=Path(sys.argv[1])
data=path.read_bytes()
l=data.decode().splitlines()
n=int(l[0])
rows=[]
D=13293998056584952174157235
for line in l[1:]:
    a,b,c,d=map(int,line.split()[:4])
    u,v=F(a,b),F(c,d)
    assert 0<u<v and v**3-u**3==D
    rows.append((u,v))
assert len(rows)==n==19028
base=rows[2]+rows[11]
B=0;Am=0;index=0
for i,r in enumerate(rows):
    if i in (2,11): continue
    g=base+r
    scale=lcm(*(z.denominator for z in g))
    v=[int(z*scale) for z in g]
    A=max(v)
    H=2**16*6*A**2*(2*A*(A+1))**3
    if H>B: B=H;Am=A;index=i
print('points sha256',sha256(data).hexdigest(),'third rows',n-2)
print('worst row index',index,'input A bit length',Am.bit_length(),'maximum rank-two multiplicative height bits',B.bit_length())
print('base signed native pairs',rows[2],rows[11])
