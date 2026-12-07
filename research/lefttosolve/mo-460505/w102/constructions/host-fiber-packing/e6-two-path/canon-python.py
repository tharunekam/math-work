from itertools import product,permutations
import re,json,glob

def vec(x):return tuple(x//3**i%3 for i in range(7))
def num(v):return sum(x*3**i for i,x in enumerate(v))
def canon(v):return num(v) if next(x for x in v if x)==1 else num(tuple(-x%3 for x in v))
def parse(line):
 a,b=line.split(' H ');l,y,k=a.split(' Y ')[0][11:],a.split(' Y ')[1].split(' K ')[0],a.split(' K ')[1]
 return tuple(map(int,l.split())),tuple(map(int,y.split())),tuple(map(int,k.split())),tuple(tuple(map(int,g.strip(',').split(','))) for g in re.findall(r'\[([^\]]+)\]',b))
def normal(row):
 L,Y,K,H=row;L=list(map(vec,L));Y=list(map(vec,Y));K=list(map(vec,K));H=[list(map(vec,h)) for h in H];best=None
 for sw,r1,r2 in product(range(2),repeat=3):
  a=L[4*sw:4*sw+4];b=L[4*(1-sw):4*(1-sw)+4]
  if r1:a=a[::-1]
  if r2:b=b[::-1]
  d=[[(a[j+1][i]-a[j][i])%3 for i in range(5)] for j in range(2)];p=[tuple(i for i in range(5) if dd[i]) for dd in d];assert len(set(p[0]+p[1]))==4;last=next(i for i in range(5) if i not in p[0]+p[1]);
  for pa,pb,s in product(permutations(p[0]),permutations(p[1]),(1,2)):
   pp=pa+pb+(last,);ss=tuple(d[0][i] for i in pa)+tuple(d[1][i] for i in pb)+(s,)
   def tr(v):
    x,y=v[5+sw],v[6-sw];u=tuple((v[i]-x*a[0][i]-y*b[0][i])*sg%3 for i,sg in zip(pp,ss));return canon(u+(x,y))
   q=tuple(map(tr,a+b)),tuple(sorted(map(tr,Y))),tuple(sorted(map(tr,K))),tuple(sorted(tuple(sorted(map(tr,h))) for h in H))
   if best is None or q<best:best=q
 return best
if __name__=='__main__':
 def orient(x,k):
  v=vec(x);assert v[k] in (1,2);return num(tuple(t*v[k]%3 for t in v))
 rows=[]
 for fn in sorted(glob.glob('four-survivors-*.json')):
  for r in json.load(open(fn)):
   L=tuple(orient(x,5+i//4) for i,x in enumerate(r['L']))
   K=tuple(sorted(set(r['L'])|set(r['Y'])|set(r['T'])|{1,3,9,27,81}))
   rows.append((L,tuple(r['Y']),K,tuple(tuple(S) for S in r['hosts'])))
 print('raw',len(rows));assert all(len(r[0])==8 and len(r[1])==4 for r in rows);C={normal(r) for r in rows};print('classes',len(C));open('four-classes-python.json','w').write(json.dumps(sorted(C),separators=(',',':'))+'\n')
