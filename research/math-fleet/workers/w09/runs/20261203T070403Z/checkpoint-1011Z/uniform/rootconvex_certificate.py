"""Lift sparse LP bases to exact square-gap certificates for finite H2 dimensions."""
from rootconvex import *
from fractions import Fraction
from sympy import SparseMatrix, Matrix, Rational
import json
def certify(n):
 A=left_measure(n);B=right_measure(n);parts=list(A);ix={p:i for i,p in enumerate(parts)}
 c=[A[p]-B.get(p,0) for p in parts]
 gen=set()
 for m,p in enumerate(parts):
  for i in range(n):
   for j in range(i+1,n):
    if p[i] and p[j]:
     a=list(p);a[i]+=1;a[j]-=1
     b=list(p);b[i]-=1;b[j]+=1
     x,y=sorted([ix[tuple(sorted(a,reverse=True))],ix[tuple(sorted(b,reverse=True))]])
     gen.add((m,x,y))
 gen=sorted(gen);rows=[];cols=[];data=[]
 for j,(m,x,y) in enumerate(gen):
  rows.extend([m,x,y]);cols.extend([j]*3);data.extend([-2,1,1])
 G=coo_matrix((data,(rows,cols)),shape=(len(parts),len(gen))).tocsc()
 scale=n**(2*n-3)
 q=linprog(np.ones(len(gen)),A_eq=G,b_eq=[float(v*scale) for v in c],bounds=(0,None),method='highs')
 if not q.success:print(n,q.message);return
 idx=np.where(q.x>1e-5)[0]
 dense=G[:,idx].toarray()
 F=SparseMatrix(dense)
 count=0
 sol=F.gauss_jordan_solve(Matrix([Rational(v.numerator,v.denominator) for v in c]))[0]
 assert all(v>0 for v in sol)
 for i in range(len(parts)):
  v=sum(int(dense[i,j])*sol[j] for j in range(len(idx)) if dense[i,j])
  assert v==Rational(c[i].numerator,c[i].denominator)
 rows=[{'middle':list(parts[gen[j][0]]),'first':list(parts[gen[j][1]]),'second':list(parts[gen[j][2]]),'weight':str(v)} for j,v in zip(idx,sol)]
 out=Path(__file__).resolve().parent/f'rootconvex-n{n}.json'
 out.write_text(json.dumps(dict(n=n,generators=rows),separators=(',',':'))+'\n')
 print(n,len(parts),len(gen),len(rows),'exactly verified',flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):certify(n)
