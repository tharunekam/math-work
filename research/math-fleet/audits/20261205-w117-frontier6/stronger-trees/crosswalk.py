"""Test the two new guard implicates on every genuine surviving leaf of the original full splitting tree."""
import collections,gzip,hashlib,json,sys
from pathlib import Path
D=Path(__file__).resolve().parent;R=D.parent;sys.path.insert(0,str(R/'input'))
from residual_rup import OriginalFormula,read_inputs
oracle=OriginalFormula(read_inputs(R/'input/inputs')[0])
data=gzip.decompress((R/'extraction/global-frontier.json.gz').read_bytes());fleet=json.loads(data)
assert hashlib.sha256(data).hexdigest()=='3f15604b434f2ebb3e668e20292d4850ea36c57a13d99a1498794e77bd17741a'
base=[('external28',fleet['initial_externally_exhausted']),('external1098',[x['cube'] for x in fleet['complete_subcube_runs']]),('pending53',fleet['pending'])]
root={}
for family,cubes in base:
 for i,c in enumerate(cubes):
  n=root
  for w in c:
   assert 'end' not in n and n.setdefault('width',abs(w))==abs(w)
   n=n.setdefault(w,{})
  assert not n;n['end']=(family,i)
holes=[]
def missing(n,p):
 if 'end' in n:return
 v=n['width']
 for w in (v,-v):
  if w in n:missing(n[w],p+[w])
  else:holes.append(p+[w])
missing(root,[]);assert len(holes)==1012
base.append(('omitted1012',holes))
targets={}
for target in sys.argv[1:]:
 receipt=json.loads((D/target/'receipt.json').read_bytes());targets[target]=receipt['guard']
out=dict(original_partition_sha256=hashlib.sha256(data).hexdigest(),total_original=sum(map(lambda r:len(r[1]),base)),source_formula_sha256=hashlib.sha256((R/'input/inputs/formula.cnf').read_bytes()).hexdigest(),guards=targets,source_only_conflicts=collections.Counter(),cases={})
for name in targets:out['cases'][name]=dict(exact=[],nearby=[],by_missing=collections.Counter())
for family,cubes in base:
 for i,c in enumerate(cubes):
  cf,reason,_=oracle.propagate(c,[])
  if cf is not None:
   out['source_only_conflicts'][family]+=1;continue
  found=set(reason)
  for name,g in targets.items():
   if any(-l in found for l in g):continue
   absent=[l for l in g if l not in found]
   stats=out['cases'][name];stats['by_missing'][len(absent)]+=1
   if not absent:stats['exact'].append([family,i])
   if len(absent)<=4:stats['nearby'].append(dict(family=family,index=i,missing=absent))
assert out['total_original']==2191 and sum(out['source_only_conflicts'].values())==485
(D/'strengthened-transfer-2191.json').write_text(json.dumps(out,indent=2)+'\n')
for k,v in out['cases'].items():print(k,'exact',v['exact'],'nearest',list(sorted(v['by_missing'].items()))[:3],flush=True)
