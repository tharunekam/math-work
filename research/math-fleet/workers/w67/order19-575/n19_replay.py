"""Independent integer replay of a two-new-vertex obstruction for a public
17-vertex parent. The optional deletion fingerprints use the published
extremizer catalogues. Independently evaluates the local projection rows
without looking up the generator's enumerated local bounds."""
from pathlib import Path
from functools import lru_cache
import itertools,json,sys,hashlib,argparse,ctypes,os
import numpy as np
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
 count=__import__('math').comb(n,6)*5
 if 0<=index<count:
  sid,h=divmod(index,5)
  return SIX_SETS[sid],63,h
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
 if k==6:
  assert R==63 and 0<=h<=4
  return six_bound(base_code)[h]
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

SIX_SETS=list(itertools.combinations(vs,6))
INCIDENT=[sum(1<<i for i,t in enumerate(ts) if v in t) for v in vs]
@lru_cache(None)
def profiles(order,step):
 file=Path(f'fingerprint-{order}-{step}.npy')
 assert 7<=order<=17 and step in (1,2)
 assert hashlib.sha256(file.read_bytes()).hexdigest()==HASHES[file.name]['sha256']
 return set(map(int,np.load(file,allow_pickle=False)))
@lru_cache(None)
def six_bound(code):
 out=(ctypes.c_int*5)()
 lib.local_six(ctypes.c_uint(code),out)
 return tuple(out)
@lru_cache(None)
def matrix(kind,S,base,tightened):
 if kind==4:
  assert S in (0,1)
  return [(m+i,1 if S==0 else -1) for i in vs],(15 if S==0 else -10)
 if kind==3:return local_model(S,base)
 variables,shape,cap=incidence(kind,S)
 if kind==2:return [(v,1) for v in variables],cap
 induced=base&shape;h=induced.bit_count()
 order=S.bit_count()+1+kind
 if order in tightened:
  deg=[(induced&v).bit_count() for v in INCIDENT]
  key=(h<<45)+(sum(x*x for x in deg)<<26)+sum(x*x*x for x in deg)
  cap-=int(key not in profiles(order,kind+1))
 return [(v,1) for v in variables],(2 if kind==0 else 1)*(cap-h)
def replay(doc,expected_id,expected_base):
 tightened=tuple(doc['tightened_orders'])
 assert len(set(tightened))==len(tightened) and all(7<=y<=17 for y in tightened)
 assert doc['ex']==ex and doc['summary']['complete'] is True and doc['summary']['unresolved']==0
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
    var,rhs=matrix(kind,s,base,tightened)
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
 assert doc['summary']['nodes']==2*len(leaf_refs)-1 and doc['summary']['leaves']==len(leaf_refs)
 return {'row':expected_id,'leaves':len(leaf_refs),'nodes':2*len(leaf_refs)-1,
  'maximum_rational_leaf':max(costs,key=lambda t:__import__('fractions').Fraction(*t))}
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('files',nargs='+',type=Path)
 p.add_argument('--profile-manifest',type=Path,default=Path('order19-data-manifest.json'))
 p.add_argument('--shared-object',type=Path,default=Path('local6.so'))
 args=p.parse_args()
 rows=[int(z) for z in Path('published17masks.txt').read_text().splitlines()]
 assert len(rows)==2028 and hashlib.sha256(Path('published17masks.txt').read_bytes()).hexdigest()=='935c22a6eead9f9cca6005f0f07776b749cda76624d94378fb517b03faf745d8'
 HASHES=json.loads(args.profile_manifest.read_bytes())
 lib=ctypes.CDLL(str(args.shared_object.resolve()))
 lib.local_six.argtypes=[ctypes.c_uint,ctypes.POINTER(ctypes.c_int)];lib.local_six.restype=None
 for f in args.files:
  s=f.read_bytes();doc=json.loads(s);i=doc['summary']['row']
  assert 0<=i<2028
  r=replay(doc,i,rows[i]);r['certificate_sha256']=hashlib.sha256(s).hexdigest();print(json.dumps(r),flush=True)
  matrix.cache_clear();local_model.cache_clear()
