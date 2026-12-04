from bases import *
from math import gcd,isqrt,prod,factorial
sys.path.insert(0,str(root/'root'));from fixed_ratio_selmer import certificate
def ceil_sqrt(q):return 1+isqrt(q.numerator//q.denominator)
def bounds(r):
 d=ds[r];G=[(4*F(x),8*F(y)+(4 if d%2 else 0)) for x,y in data[str(d)]]
 cert=certificate(d);assert cert['rank_upper_bound']==r
 lglo=F(693147,10**6);lghi=F(693148,10**6);step=4;N=4**step
 def blog(a,b):
  z=a.bit_length()-b.bit_length()
  if (a<b<<z) if z>=0 else (a<<(-z)<b):z-=1
  return z
 def interval(P):
  X=P[0]/4;a,b=X.numerator,X.denominator
  for i in range(step):
   v=a**4-2*d*d*a*b**3;w=4*a**3*b+d*d*b**4;g=gcd(v,w);a,b=v//g,w//g
   if b<0:a,b=-a,-b
  hs=max(abs(a)**3,d*d*b**3);delta=gcd(abs(a),d)**2;extra=9 if d%3 else 1
  lo=blog(hs,32*delta*extra);hi=blog(5*hs,delta)+1
  assert lo>0;return lo*lglo/(3*N),hi*lghi/(3*N)
 diag=[interval(g) for g in G];mat={};eps=F(0)
 for i,p in enumerate(G):
  for j in range(i+1):
   if i==j:l,u=diag[i]
   else:
    lo,hi=interval(add(p,G[j]));l=(lo-diag[i][1]-diag[j][1])/2;u=(hi-diag[i][0]-diag[j][0])/2
   mat[i,j]=mat[j,i]=(l+u)/2;eps=max(eps,(u-l)/2)
 Q=Matrix(r,r,lambda i,j:mat[i,j]);upper=Q+r*eps*Matrix.eye(r);lower=Q-r*eps*Matrix.eye(r)
 assert all(lower[:i,:i].det()>0 for i in range(1,r+1))
 D=upper.det();cov=ceil_sqrt(F(D.p,D.q));lb=2*(d.bit_length()-1)*lglo/9-5*lghi/3-(F(4)*lghi/3 if d%3 else 0)
 # log9 < 4log2; log2 constants bound strictly.
 k=r//2;vol=F(3**k,factorial(k)) if r%2==0 else F(2**(k+1)*3**k,prod(range(1,r+1,2)))
 cap=F(cov,vol)**2*(4/lb)**r;I=isqrt(cap.numerator//cap.denominator)
 print('rank',r,'selmer upper',cert['rank_upper_bound'],'strict lower norm',float(lb),'covolume upper',cov,'index cap',I,flush=True)
 (h/f'sat{r}.cap').write_text(str(I)+'\n')
 PP='['+','.join('['+','.join(str(F(t)) for t in p)+']' for p in data[str(d)])+']'
 cm=f'[0,0,1,0,{(d*d-1)//4}]' if d%2 else f'[0,0,0,0,{d*d//4}]'
 (h/f'sat{r}.gp').write_text(f'E=ellinit({cm});P={PP};S=ellsaturation(E,P,{I+2});print(S);print("det ratio ",matdet(ellheightmatrix(E,P))/matdet(ellheightmatrix(E,S)));quit;\n')
if __name__=='__main__':
 for r in (7,9,10):bounds(r)
