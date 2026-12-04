from pathlib import Path
import ast,json,itertools,re,sys
from fractions import Fraction as F
D=Path(__file__).parent
def det(mat):
 a=[list(r) for r in mat];d=1;sgn=1
 for i in range(len(a)-1):
  if not a[i][i]:
   j=next((j for j in range(i+1,len(a)) if a[j][i]),None)
   if j is None:return 0
   a[i],a[j]=a[j],a[i];sgn=-sgn
  for j in range(i+1,len(a)):
   for k in range(i+1,len(a)):
    n=a[j][k]*a[i][i]-a[j][i]*a[i][k];assert not n%d;a[j][k]=n//d
  d=a[i][i]
 return sgn*a[-1][-1]
def parse(k):
 txt=(D/f'magma{k}.txt').read_text()
 src=(D/f'basis{k}.m').read_text()
 pts=ast.literal_eval(re.search(r'P in (\[\[.+\]\])\];',src).group(1))+['infinity difference']
 rank=txt.split('DECOMPOSITION [')[1].split(']')[0].count('0')
 def row(z):
  v=[0]*rank
  for sgn,n,i in re.findall(r'([-+]?)(?:(\d+)\*)?A\.(\d+)',z.replace(' ','')):v[int(i)-1]+=(-1 if sgn=='-' else 1)*int(n or 1)
  return v
 rows=[row(line) for line in txt.split('COORDINATES [')[1].split('INDEX')[0].splitlines() if 'A.' in line or 'generic: 0' in line]
 assert len(pts)==len(rows) and 'FLAGS true true' in txt and 'INDEX 1' in txt
 tr=row(txt.split('generic: TRACE ')[1].splitlines()[0]);assert any(v%5 for v in tr)
 wanted=[F(-1),F(1),F(-2),F(2),F(-1,2)]
 prefix=sorted(range(len(pts)-1),key=lambda i: (wanted.index(F(pts[i][0],pts[i][2])) if F(pts[i][0],pts[i][2]) in wanted else 99,pts[i][2],abs(pts[i][0])))
 for idx in itertools.combinations(prefix,rank-1):
  ix=list(idx)+[len(pts)-1];basis=[rows[i] for i in ix];dd=det(basis)
  if abs(dd)==1:break
 else:raise ValueError('no unit minor')
 return dict(coefficient=k,rank=rank,points=[pts[i] for i in ix],rows=basis,determinant=dd,trace_magma=tr,trace_chosen=[det(basis[:i]+[tr]+basis[i+1:])//dd for i in range(rank)])
if __name__=='__main__':print(json.dumps(parse(int(sys.argv[1])),indent=2))
