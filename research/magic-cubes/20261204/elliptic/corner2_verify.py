from fractions import Fraction as F
from pathlib import Path
from collections import Counter
from sympy import integer_nthroot
from group import plus,neg
from itertools import chain
import sys

def mul(P,n):
 if n<0:return mul(neg(P),-n)
 if n==0:return None
 Q=mul(P,n//2);R=plus(Q,Q);return plus(R,P)if n%2 else R

def cube(a):
 b,i=integer_nthroot(abs(a.numerator),3);c,j=integer_nthroot(a.denominator,3)
 return F(b if a>=0 else -b,c)if i and j else None

r=[list(map(F,l.split()))for l in Path('corner2-model.txt').read_text().splitlines()];(D,d,x0,y0),*G=r;v=(y0+4*D)/(8*D);counts=Counter()
for s in chain.from_iterable(Path(arg).read_text().splitlines() for arg in sys.argv[1:]):
 tors,*vec=map(int,s.split());P=mul((0,4*d*D),tors)
 for Q,n in zip(G,vec):P=plus(P,mul(tuple(Q),n))
 if P is None:counts['infinity']+=1;print(s,'infinity');continue
 xx,yy=P
 if yy==d*y0:counts['zero denominator']+=1;continue
 z=cube(x0**3/(yy-d*y0));
 if z is None:counts['noncube z^3']+=1;continue
 X=xx*z*z/x0;Y=y0+d*z**3;assert Y*Y==X**3+16*D*D
 b=(Y+4*D)/(8*D);A=cube(b/v);B=cube((1-b)/(1-v))
 if A is None or B is None:counts['incompatible class']+=1;continue
 roots=[F(1),F(4,3),1/z,F(1,9),F(10,9),A/z,F(61,42),F(23,14),B/z]
 assert all(roots[3*i+j]**3==roots[3*i]**3+roots[j]**3-roots[0]**3 for i in range(3)for j in range(3))
 print(s,roots,'positive',min(roots)>0,'distinct',len(set(roots))==9);counts['positive distinct'if min(roots)>0 and len(set(roots))==9 else 'nonpositive or repeated']+=1
print(counts)
