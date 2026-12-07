from fractions import Fraction as Q
lam=Q(49,5)
c=[0,1,1,Q(9,25)]
# h'' = (1−4y)h_yy−2h_y for y=x(1−x).
dy=[i*q for i,q in enumerate(c)][1:]
dyy=[i*q for i,q in enumerate(dy)][1:]
def co(a,i):return a[i] if 0<=i<len(a) else 0
barrier=[-co(dyy,i)+4*co(dyy,i-1)+2*co(dy,i)-lam*c[i] for i in range(len(c))]
assert barrier==[0,Q(1,25),1,Q(-441,125)]
assert barrier[2]+barrier[3]/4>0
C=27/(256*lam)
assert C==Q(135,12544)<Q(221,1000)**3
print('barrier:',*[str(c) for c in barrier])
print('cubic coefficient:',C,'less than',Q(221,1000)**3)
