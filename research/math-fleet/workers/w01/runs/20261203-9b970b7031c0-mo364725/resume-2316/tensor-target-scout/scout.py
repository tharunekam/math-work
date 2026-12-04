import gzip,hashlib,json,re
from pathlib import Path
from collections import defaultdict
r=Path('/workspace/scratch/f1d5558bde9c/submission/data')
memo=defaultdict(lambda: {'sources':[],'text':[],'title':''})
def add(i,t,s,source):
 e=memo[i];e['title']=t or e['title'];e['text'].append(s);e['sources'].append(source)
for name in ['catalog.json','extra.json']:
 for x in json.loads((r/name).read_text())['problems']:
  add(x['id'],x.get('title',''),x.get('statement','')+' '+x.get('lean',''),name)
for x in json.loads((r/'extra2.json').read_text())['rows']:add(x[0],x[1],x[4],'extra2.json')
for x in json.load(gzip.open(r/'extra3.json.gz','rt'))['rows']:add('mo-'+str(x[0]),x[1],x[9],'extra3.json.gz')
for i,x in json.loads((r/'statements.json').read_text()).items():add(i,'',x.get('lean',''),'statements.json')
root=Path('work/mo364725/resume-2316/tensor-target-scout')
over=json.loads(Path('fleet/cas-20261203234749-control.json').read_text())['assignments']
def shard(i):return int.from_bytes(hashlib.sha256(i.encode()).digest(),'big')%10+1
def assigned(i):return over.get(i,'w%02d'%shard(i))=='w01'
concepts={
 'unit':r'unimodular|unit minor|determinant.{0,20}(?:±|\\pm|plus or minus|absolute value one)|basis minor',
 'circuit':r'circuits?|graver bas|oriented matroid|integer kernel|integral kernel|primitive dependenc|minimal depend',
 'lattice':r'lattice|\\mathbb\s*\{?Z|integer|integral|primitive|saturat',
 'basis':r'basi[se]|generating set|full.rank|subdeterminant|submatrix|submatrices|minor|subfamily',
 'matrix':r'matrix|matrices|columns?|vectors?|vector configuration',
 'sign':r'sign[s e]|0,?\s*±\s*1|zero.one|[01],\s*-?1'
}
patterns={k:re.compile(v,re.I|re.S) for k,v in concepts.items()}
near=[]
for i,e in memo.items():
 s=e['title']+' '+' '.join(e['text']); hits={k for k,reg in patterns.items() if reg.search(s)}
 if (('unit'in hits and {'circuit','lattice','basis','matrix'}<=hits) or
  ('unit'in hits and {'basis','matrix'}<=hits and re.search(r'generat|lattice',s,re.I)) or
  ({'circuit','lattice','basis','matrix','sign'}<=hits and re.search('support|primitiv|lattice basis|integer kernel',s,re.I))):
  near.append({'id':i,'title':e['title'],'shard':shard(i),'assigned':assigned(i),'sources':e['sources'],'hits':sorted(hits)})
for e in near:
 if e['assigned'] or 'circuit' in e['hits'] and 'unit' in e['hits']:
  print(e['id'],e['assigned'],e['title'][:100],e['hits'])
(root/'matches.json').write_text(json.dumps({'catalog_ids':len(memo),'eligible_root_ids':sum(assigned(i) for i in memo),'nearby_all_shards':near,'overrides':over},indent=2)+'\n')
print('TOTAL',len(memo),sum(assigned(i) for i in memo),'candidateAll',len(near), 'eligible',sum(e['assigned'] for e in near))
if __name__=='__main__':
 import sys
 for i in sys.argv[1:]:
  print(i,memo[i]['title'],'\n',(' '.join(memo[i]['text']))[:1100])
