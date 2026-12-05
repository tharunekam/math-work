"""Integer-only replay of the joint order19 exclusion tree for one or more
17-vertex parent masks. Assumes the listed earlier extremal numbers and the
branch maximum-deletion cap 485. No LP/SAT solver, approximate arithmetic,
extra shape fingerprint or positive matching assumption is used."""
from pathlib import Path
from functools import lru_cache
import itertools,json,sys,hashlib
n=17;vs=list(range(n));pairs=list(itertools.combinations(vs,2));ts=list(itertools.combinations(vs,3))
m=len(pairs);w=m+n
ex=[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275,335,405,485]
@lru_cache(None)
def incidence(kind,S):
 if kind==2:
  assert 0<=S<m
  i,j=pairs[S];return [S,m+i,m+j],(),3
 assert kind in (0,1) and 0<=S<1<<n
 points=[i for i in vs if S>>i&1]; k=len(points)
 length=k+1+kind
 assert length<=18
 edge_indices=[i for i,(x,y) in enumerate(pairs) if S>>x&S>>y&1]
 triples=sum(1<<i for i,(x,y,z) in enumerate(ts) if S>>x&S>>y&S>>z&1)
 return edge_indices+([m+i for i in points] if kind else []),triples,ex[length]
@lru_cache(None)
def local_key(index):
 for k in (3,4,5):
  rows=[(r,h) for r in range(1<<k) if r.bit_count()>=2 for h in (1,2,3)]+[(0,0)]
  count=__import__('math').comb(n,k)*len(rows)
  if index>=count:index-=count;continue
  sid,local=divmod(index,len(rows));T=next(itertools.islice(itertools.combinations(vs,k),sid,None));R,h=rows[local]
  return T,R,h
 raise ValueError('bad local index')
@lru_cache(None)
def old_overlaps(k,base_code):
 smallps=list(itertools.combinations(range(k),2));smallts=list(itertools.combinations(range(k),3))
 forbidden=[sum(1<<smallps.index(p) for p in itertools.combinations(t,2)) for j,t in enumerate(smallts) if base_code>>j&1]
 legal=[a for a in range(1<<len(smallps)) if not any(a&t==t for t in forbidden)]
 # Enumerate all two-link color choices independently of the generator's subset transform.
 scores={}
 for ai,a in enumerate(legal):
  for b in legal[ai:]:
   inter=a&b
   val=a.bit_count()+b.bit_count()
   if val>scores.get(inter,-1):scores[inter]=val
 return scores
@lru_cache(None)
def local_rhs(k,base_code,R,h):
 ps=list(itertools.combinations(range(k),2))
 options=[]
 s=R
 while True:
  edges=sum(1<<l for l,(a,b) in enumerate(ps) if s>>a&s>>b&1)
  options.append((s.bit_count(),edges))
  if s==0:break
  s=(s-1)&R
 return max(v+h*max(s for s,e in options if not(e&overlap)) for overlap,v in old_overlaps(k,base_code).items())
@lru_cache(None)
def local_model(idx,base):
 T,R,h=local_key(idx);k=len(T)
 code=sum(1<<j for j,t in enumerate(itertools.combinations(T,3)) if base>>ts.index(t)&1)
 coeff=[(l,1) for l,(a,b) in enumerate(pairs) if a in T and b in T]
 coeff+=[(m+v,h) for j,v in enumerate(T) if R>>j&1]
 return coeff,local_rhs(k,code,R,h)

def matrix(kind,S,base):
 if kind==3:return local_model(S,base)
 variables,shape,cap=incidence(kind,S)
 if kind==2:return [(v,1) for v in variables],cap
 h=(base&shape).bit_count()
 return [(v,1) for v in variables],(2 if kind==0 else 1)*(cap-h)
def replay(doc,expected_id,expected_base):
 assert not doc['tightened_orders'] and doc['ex']==ex
 assert doc['summary']['row']==expected_id
 base=int(doc['base']);assert base==expected_base and base.bit_count()==405
 leaf_refs=set();costs=[]
 def walk(t,path):
  if 'proved_leaf' in t:
   lid=t['proved_leaf'];assert lid not in leaf_refs;leaf_refs.add(lid)
   data=doc['leaves'][lid];assert data['fixed']==path
   D=data['D'];assert isinstance(D,int) and D>0
   cover=[0]*w;cost=0
   for (kind,s),a in data['weights']:
    assert isinstance(a,int) and a>=0
    var,rhs=matrix(kind,s,base)
    for j,factor in var:cover[j]+=a*factor
    cost+=a*rhs
   fixed=dict(path)
   for j,coverage in enumerate(cover):
    coeff=D-coverage
    if j in fixed:cost+=coeff*fixed[j]
    else:cost+=max(0,coeff*(2 if j<m else 1))
   assert cost==data['upper'] and cost<170*D
   costs.append((cost,D));return
  assert set(t)=={'branch','zero','one'}
  i=t['branch'];assert m<=i<w and i not in dict(path)
  walk(t['zero'],path+[[i,0]])
  walk(t['one'],path+[[i,1]])
 walk(doc['tree'],[])
 assert leaf_refs==set(range(len(doc['leaves'])))
 return {'row':expected_id,'leaves':len(leaf_refs),'nodes':2*len(leaf_refs)-1,
  'maximum_rational_leaf':max(costs,key=lambda t:__import__('fractions').Fraction(*t))}
if __name__=='__main__':
 rows=[int(z) for z in Path('published17masks.txt').read_text().splitlines()]
 for i in map(int,sys.argv[1:]):
  f=Path(f'plainlocal19-row{i}.json');s=f.read_bytes()
  r=replay(json.loads(s),i,rows[i]);r['certificate_sha256']=hashlib.sha256(s).hexdigest();print(json.dumps(r))
