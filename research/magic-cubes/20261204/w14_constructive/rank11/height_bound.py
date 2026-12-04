"""Certify canonical-height and regulator bounds using integer duplication on the minimal Kummer line."""
from fractions import Fraction as F
from math import gcd,isqrt
from data import *
sys=__import__('sys');sys.path.insert(0,str(here.parent));from weighted_completion_verify import add
G0=[[int(z) for z in l.split()] for l in (here/'gram.tsv').read_text().splitlines()]
assert len(G0)==11 and all(len(l)==11 for l in G0)
N=4**3
def limits(P):
    x=P[0]/4;a,b=x.numerator,x.denominator
    for i in range(3):
        A=a**4-2*d*d*a*b**3;B=4*a**3*b+d*d*b**4
        g=gcd(A,B);a,b=A//g,B//g
        if b<0:a,b=-a,-b
    largest=max(abs(a)**3,d*d*b**3);D=gcd(abs(a),d)
    # For a positive rational z, floor(log2 z) is found by integer comparisons.
    def binarylog(k,m):
        n=k.bit_length()-m.bit_length()
        if (k < m<<n) if n>=0 else (k<<-n < m):n-=1
        return n
    lo=binarylog(largest,32*D*D);hi=binarylog(5*largest,D*D)+1
    assert lo>0
    return F(lo*693147,10**6*3*N),F(hi*693148,10**6*3*N)
bounds=[limits(P) for P in G]
err=F(0)
def match(i,j,z):
    global err
    v=F(G0[i][j],10**6);err=max(err,abs(v-z[0]),abs(v-z[1]))
for i,P in enumerate(G):
    match(i,i,bounds[i])
    for j,Q in enumerate(G[:i]):
        lo,hi=limits(add(P,Q))
        match(i,j,((lo-bounds[i][1]-bounds[j][1])/2,(hi-bounds[i][0]-bounds[j][0])/2))
print('upper individual pairing error versus printed integer Gram matrix divided by 1e6',err)
major=Matrix(G0)/10**6+11*err*Matrix.eye(11)
det=major.det();assert all(major[:i,:i].det()>0 for i in range(1,12))
reg_up=1+isqrt(det.numerator//det.denominator)
print('rigorous full-rank published lattice covolume upper',reg_up)
assert 2*(d.bit_length()-1)*693147*3-5*693148*9>11*27*10**6
# Above uses log2 bounds for 2/9 log d - 1/3 log 32.
# Unit 11-ball has volume 64*pi^5/10395 > 64*3^5/10395.
# An index m must satisfy m² < covolume_up² / (volume_lower²*(11/4)^11).
idx2=F(reg_up*10395,64*3**5)**2*F(4,11)**11
cap=isqrt(idx2.numerator//idx2.denominator)
print('lower bound for every nonzero canonical squared norm',11,'upper possible index',cap)
assert cap<3000
