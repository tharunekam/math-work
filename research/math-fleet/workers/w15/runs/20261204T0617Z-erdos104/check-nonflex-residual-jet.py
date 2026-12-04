import sympy as s
from itertools import product
Q=s.Rational
# Formal Taylor coefficients, exact rational arithmetic.
N=4
Z=(Q(0),)*(N+1)
O=(Q(1),)+Z[1:]
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def sub(a,b):return add(a,neg(b))
def mul(a,b):return tuple(sum(a[j]*b[i-j] for j in range(i+1)) for i in range(N+1))
def inv(a):
 assert a[0]!=0
 b=[1/a[0]]
 for k in range(1,N+1): b.append(-sum(a[j]*b[k-j] for j in range(1,k+1))/a[0])
 return tuple(b)
def div(a,b):return mul(a,inv(b))
def scale(a,c):return tuple(c*x for x in a)
def cross(a,b):return tuple(sub(mul(a[(i+1)%3],b[(i+2)%3]),mul(a[(i+2)%3],b[(i+1)%3])) for i in range(3))
def det(a,b):return sub(mul(a[0],b[1]),mul(a[1],b[0]))
def total(xs):
 r=Z
 for x in xs:r=add(r,x)
 return r
def shift(a,k):return (Z[:k]+a)[:N+1]
def sqrt(a,r):
 assert r>0 and r*r==a[0]
 b=[r]
 for k in range(1,N+1):b.append((a[k]-sum(b[j]*b[k-j] for j in range(1,k)))/(2*r))
 return tuple(b)
# dx/dt=-F_y, dy/dt=F_x. Need x through N+2, y through N+1.
def input_jets(a,b):
 x=[Q(0)]*(N+3);y=x.copy()
 def coeff(u,v,k):return sum(u[j]*v[k-j] for j in range(k+1))
 for k in range(N+2):
  xx,xy,yy=coeff(x,x,k),coeff(x,y,k),coeff(y,y,k)
  x[k+1]=(-2*y[k]+(b*xx+2*(a+1)*xy+3*b*yy)/4)/(k+1)
  y[k+1]=((1 if k==0 else 0)-(3*a*xx+2*b*xy+(a+1)*yy)/4)/(k+1)
 assert x[:5]==[0,0,-1,b/4,-(a+1)/12]
 assert y[:4]==[0,1,0,-(a+1)/12]
 return x,y
cells=[(i,5+j,10+i+j-2) for i in range(5) for j in range(5) if 2<=i+j<=6]
def calc(a,b):
 a,b=Q(a),Q(b)
 x,y=input_jets(a,b)
 L=[(tuple(x[k+2]*n**(k+2) for k in range(N+1)),tuple(y[k+1]*n**(k+1) for k in range(N+1)),O) for n in range(3,13)]
 for k in range(2,7):
  pairs=[(i,j-5) for i,j,d in cells if d==10+k-2]
  (i,j),(u,v)=pairs[:2]
  D=cross(cross(L[i],L[5+j]),cross(L[u],L[5+v]))
  L.append(tuple(div(x,D[1]) for x in D))
 M=[[[Q(0)]*30 for e in cells] for k in range(N+1)]
 C=[]; alphas=[]
 for e,ls in enumerate(cells):
  A,B,D=[L[l] for l in ls]
  h=cross(A,B); X,Y=neg(div(h[0],h[2])),neg(div(h[1],h[2]))
  assert sub(add(mul(D[0],X),mul(D[1],Y)),D[2])==Z
  C.append((X,Y)); al=[det(B,D),det(D,A),det(A,B)];alphas.append(al)
  for l,v in zip(ls,al):
   u=neg(mul(v,sub(mul(L[l][0],Y),mul(L[l][1],X))))
   for k in range(N+1):M[k][e][2*l]=v[k];M[k][e][2*l+1]=u[k]
 M=list(map(s.Matrix,M)); K=M[0].T.nullspace();assert len(K)==1 and K[0][-1]!=0
 w0=K[0]/K[0][-1]; cols=M[0].rref()[1];assert len(cols)==18
 invmat=M[0][:-1,list(cols)].T.inv();w=[w0]
 for k in range(1,N+1):
  rhs=-sum((M[j].T*w[k-j] for j in range(1,k+1)),s.zeros(30,1)); wk=invmat*rhs[list(cols),:];w.append(wk.col_join(s.zeros(1,1)))
  assert M[0].T*w[-1]==rhs
 f=[]
 for l in range(15):
  x,y,_=L[l];norm=sqrt(add(mul(y,y),shift(mul(x,x),2)),y[0])
  m=total(mul(mul(tuple(w[k][e] for k in range(N+1)),alphas[e][ls.index(l)]),add(mul(C[e][0],C[e][0]),shift(mul(C[e][1],C[e][1]),2))) for e,ls in enumerate(cells) if l in ls)
  f.append(mul(norm,m))
 sums=[total(f[z:z+5]) for z in range(0,15,5)]
 lead=[sig for sig in product((-1,1),repeat=5) if sum(sig[i]*f[i][0] for i in range(5))==0]
 assert lead==[(-1,)*5,(1,)*5]
 coeff=(2-a+3*b*b/4)/840
 assert [v[:3] for v in sums]==[(0,0,coeff),(0,0,-2*coeff),(0,0,coeff)]
 print('a,b',a,b,'family sums',sums,flush=True)
 return sums
if __name__=='__main__':
 for b in [0,1,2,3,-1,-2,4]:
  b=Q(b)
  f=calc(2+3*b*b/4,b)
  assert f[0][3]==-23*b*(b*b+4)/1848
  if b==0:assert f[0][4]==Q(3139,9240)
 print('A cubic coefficient = -23*b*(b^2+4)/1848; at b=0 A quartic coefficient = 3139/9240')
 print('all exact checks passed; SymPy',s.__version__)
