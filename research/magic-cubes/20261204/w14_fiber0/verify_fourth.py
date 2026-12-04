from fractions import Fraction as Q
from pathlib import Path
from math import lcm
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'global_after6'))
from shared_lifts import cert,restore
sys.path.insert(0,str(HERE.parent/'w14_constructive'))
from weighted_completion_verify import add,mul,rc
d=40553049143649259
X,Y,Z=-1573054062946203905,-2259257444724473323,3965730203524120
xx,yy=restore(59341471,1301,-6970,X,Y,Z,d)
assert yy*yy==xx**3-432*d*d
beta=-432*d*d
G=((xx+4*beta/xx**2)/9,yy*(1-8*beta/xx**3)/27)
lines=[s for s in (HERE/'nine_lift.txt').read_text().splitlines() if s.startswith('WEIGHTED')]
recorded={tuple(map(Q,s[len('WEIGHTED ['):-1].split(', '))) for s in lines}
assert recorded=={G}
p0=(Q(-5881949952984,25),Q(14409637548119594564,125))
p1=(Q(-19912592878808,81),Q(-78026468671250581132,729))
p2=(Q(-85551969331983,361),Q(782139315483776069617,6859))
pts=[p0,p1,p2,G]
assert all(y*y==x**3+16*d*d for x,y in pts)
l,rows=cert(pts,d)
print('modulus',l,'independence certificate',rows)
assert d%11 and l==5 and (11+1)%5!=0
kernel=[add(p1,mul(p0,-1)),add(p2,mul(p0,-1)),mul(p0,3),G]
for P in kernel: assert rc(P[1]+4*d) is not None
(HERE/'weighted_model.tsv').write_text(str(d)+'\n'+''.join(f'{x} {y}\n' for x,y in [p0,p1,p2]+kernel))
m=[str((d*d-1)//4),'4']
for x,y in pts:
 x=x/4;y=(y-4)/8
 assert y*y+y==x**3+(d*d-1)//4
 den=lcm(x.denominator,y.denominator)
 m+=list(map(str,[int(x*den),int(y*den),den]))
(HERE/'saturation.in').write_text('fiber0 0 0 1 0 '+' '.join(m)+'\n')
print('weighted generator',*G)
