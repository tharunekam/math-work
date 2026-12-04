import sympy as s
from itertools import product
# Truncated Taylor arithmetic via triples of rationals, through degree 2
Q=s.Rational
Z=(Q(0),)*3
O=(Q(1),Q(0),Q(0))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def sub(a,b):return add(a,neg(b))
def mul(a,b):return tuple(sum(a[j]*b[i-j] for j in range(i+1)) for i in range(3))
def inv(a):
 assert a[0]!=0
 return (1/a[0],-a[1]/a[0]**2,a[1]**2/a[0]**3-a[2]/a[0]**2)
def div(a,b):return mul(a,inv(b))
def scale(a,c):return tuple(c*x for x in a)
def cross(a,b):return tuple(sub(mul(a[(i+1)%3],b[(i+2)%3]),mul(a[(i+2)%3],b[(i+1)%3])) for i in range(3))
def det(a,b):return sub(mul(a[0],b[1]),mul(a[1],b[0]))
def total(xs):
 r=Z
 for x in xs:r=add(r,x)
 return r
cells=[(i,5+j,10+i+j-2) for i in range(5) for j in range(5) if 2<=i+j<=6]
def calc(a,b):
 a,b=Q(a),Q(b)
 # y(nt)=nt-(a+1)n^3 t^3/12; x(nt)=-n²t²+b n³t³/4-(a+1)n^4t^4/12
 L=[((-Q(n*n),b*n**3/4,-(a+1)*n**4/12),(Q(n),Q(0),-(a+1)*n**3/12),O) for n in range(3,13)]
 for k in range(2,7):
  pairs=[(i,j-5) for i,j,d in cells if d==10+k-2]
  (i,j),(u,v)=pairs[:2]
  D=cross(cross(L[i],L[5+j]),cross(L[u],L[5+v]))
  L.append(tuple(div(x,D[1]) for x in D))
 M=[[[Q(0)]*30 for e in cells] for k in range(3)]
 C=[]; alphas=[]
 for e,ls in enumerate(cells):
  A,B,D=[L[l] for l in ls]
  h=cross(A,B); X,Y=neg(div(h[0],h[2])),neg(div(h[1],h[2]))
  assert sub(add(mul(D[0],X),mul(D[1],Y)),D[2])==Z
  C.append((X,Y)); al=[det(B,D),det(D,A),det(A,B)];alphas.append(al)
  for l,v in zip(ls,al):
   u=neg(mul(v,sub(mul(L[l][0],Y),mul(L[l][1],X))))
   for k in range(3):M[k][e][2*l]=v[k];M[k][e][2*l+1]=u[k]
 M=list(map(s.Matrix,M)); K=M[0].T.nullspace();assert len(K)==1 and K[0][-1]!=0
 w0=K[0]/K[0][-1]; cols=M[0].rref()[1];assert len(cols)==18
 invmat=M[0][:-1,list(cols)].T.inv();w=[w0]
 for k in (1,2):
  rhs=-sum((M[j].T*w[k-j] for j in range(1,k+1)),s.zeros(30,1)); wk=invmat*rhs[list(cols),:];w.append(wk.col_join(s.zeros(1,1)))
  assert M[0].T*w[-1]==rhs
 f=[]
 for l in range(15):
  # actual |N|/t = sqrt(y'^2+t² x'^2), y' positive for these representatives
  x,y,_=L[l];norm=add(y,(Q(0),Q(0),x[0]**2/(2*y[0])))
  m=total(mul(mul(tuple(w[k][e] for k in range(3)),alphas[e][ls.index(l)]),add(mul(C[e][0],C[e][0]),(Q(0),Q(0),C[e][1][0]**2))) for e,ls in enumerate(cells) if l in ls)
  f.append(mul(norm,m))
 sums=[total(f[z:z+5]) for z in range(0,15,5)]
 lead=[sig for sig in product((-1,1),repeat=5) if sum(sig[i]*f[i][0] for i in range(5))==0]
 assert lead==[(-1,)*5,(1,)*5]
 coeff=(2-a+3*b*b/4)/840
 assert sums==[(0,0,coeff),(0,0,-2*coeff),(0,0,coeff)]
 print(a,b,sums, "A zero leading words",len(lead))
 return sums
for a,b in [(0,0),(1,0),(2,0),(0,1),(0,2),(1,1),(3,4)]:calc(a,b)
print("all exact checks passed; SymPy",s.__version__)
