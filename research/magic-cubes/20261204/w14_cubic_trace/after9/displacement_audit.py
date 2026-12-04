"""Independent exact checks for the fixed-displacement case."""
import sys,json
from pathlib import Path
from fractions import Fraction as Q
here=Path(__file__).parent
sys.path.insert(0,str(here.parent/'audit_free'))
from audit import sturm,sign,variation,dense,x,w,z,F,sp
a=sp.Rational(1,3);gap=1-a**3;N=1+a**3
l=a*(a**3-2)/N;v=(1-2*a**3)/N
zz=sp.expand((gap*v**3-3*gap*v*w+3*v**2*w**2-w**3)/l**3)
assert sp.expand(148877*zz-(592704*w**3-1417500*w**2+1528800*w-406250))==0
assert zz.subs(w,1)==2
assert Q(49,50)**3<Q(26,27)<1 and 1<Q(52,27)<Q(5,4)**3
assert (Q(1,3)+Q(5,4))/(1+Q(49,50))<Q(4,5)
assert 3*Q(4,5)**2*Q(7,15)/(1-Q(4,5)**3)+Q(1,50)<Q(93,50)
assert Q(4,5)*Q(93,50)+Q(7,15)<2
critical=list(reversed(json.loads((here/'displacement_critical.json').read_text())))
seq=sturm(critical);a,b=variation(seq,1),variation(seq,2);assert a==b and sign(critical,1)*sign(critical,2)!=0
ss=sturm(dense(F.subs(z,zz).subs(w,2)))
c,d=variation(ss,'-'),variation(ss,'+');assert c==d
print('critical degree',len(critical)-1,'endpoint signs',sign(critical,1),sign(critical,2),'interval variations',a,b,'outer endpoint variations',c,d)
