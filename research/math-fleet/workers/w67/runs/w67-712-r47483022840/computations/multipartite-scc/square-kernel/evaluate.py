"""Generate the 36 smaller cubic cells and an independent integer-coordinate coverage proof."""
import sys
from pathlib import Path
import json,itertools,math
from fractions import Fraction
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parent/'square-repair'))
from block import cone,plus
from strong import run
def inv(M):
 a=[[Fraction(k) for k in row]+[Fraction(j==i) for j in range(5)] for i,row in enumerate(M)]
 for j in range(5):
  r=next(i for i in range(j,5) if a[i][j])
  a[j],a[r]=a[r],a[j];z=a[j][j];a[j]=[v/z for v in a[j]]
  for i in range(5):
   if i!=j:
    z=a[i][j];a[i]=[x-z*y for x,y in zip(a[i],a[j])]
 return [r[5:] for r in a]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def bary(rays):
 return inv(list(zip(*rays)))
def split(v):
 i,j=max(itertools.combinations(range(5),2),key=lambda ij:sum((a-b)**2 for a,b in zip(v[ij[0]],v[ij[1]])))
 mid=plus(v[i],v[j]);l=[plus(x,x) for x in v];r=l.copy();l[i]=mid;r[j]=mid
 return l,r
def branches(groups):
 if len(groups)==1:return groups[0]
 hypers=set()
 for name,rays in groups:
  for h in bary(rays):
   if next(x for x in h if x)<0:h=[-x for x in h]
   hypers.add(tuple(h))
 choices=[]
 for h in hypers:
  L=[];R=[]
  for item in groups:
   vals=[dot(h,r) for r in item[1]]
   if max(vals)<=0:L.append(item)
   elif min(vals)>=0:R.append(item)
   else:break
  else:
   if L and R:choices.append((max(len(L),len(R)),h,L,R))
 assert choices,len(groups)
 _,h,L,R=min(choices)
 m=math.lcm(*(z.denominator for z in h));n=[int(z*m) for z in h];d=math.gcd(*n)
 return {'hyperplane':[x//d for x in n],'left':branches(L),'right':branches(R)}
if __name__=='__main__':
 roots=[]
 charts=[]
 for r in run(6)['certificates']:
  perm=tuple(r['order']);v=cone(perm)
  vertices=[v] if len(r['leaves'])==1 else list(split(v))
  assert len(vertices)==len(r['leaves'])
  inds=[]
  low=max(sum(x[1:]) for x in v)<=1
  for vert in vertices:
   co=bary(vert);co=[[z*2 for z in row] for row in co]
   assert all(y.denominator==1 for row in co for y in row)
   co=[list(map(int,row)) for row in co]
   for i,ray in enumerate(vert):assert [dot(h,ray) for h in co]==[2*int(i==j) for j in range(5)]
   idx=len(charts);charts.append({'id':idx,'order':r['order'],'low':low,'rays':vert,'coordinates':co})
   inds.append((idx,vert))
  roots.append((branches(inds),v))
 tr=branches(roots)
 def clean(x):
  if isinstance(x,dict):return {k:(v if k=='hyperplane' else clean(v)) for k,v in x.items()}
  if isinstance(x,tuple):return clean(x[0])
  return x
 tr=clean(tr)
 (p/'cells.json').write_text(json.dumps({'cells':charts,'tree':tr},indent=2)+'\n')
 print(len(charts))
