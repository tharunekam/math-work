"""Check all public guard implications only from the original DIMACS and the canonical Lean trie."""
from pathlib import Path
import hashlib,json,re,sys
formula,cover,certificate=map(Path,sys.argv[1:])
proof=json.loads(certificate.read_bytes())
raw=formula.read_bytes();text=cover.read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
assert sha(raw)==proof['original_sha256'] and git(raw)==proof['original_git']
assert git(text)==proof['canonical_guard_git']
db=[tuple(map(int,l.split()[:-1])) for l in raw.decode().splitlines()[1:]]
assert len(db)==21602==proof['original_rows']
trees={}
for name,line in re.findall(r'(?:private )?def (part[0-9]+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)',text.decode()):
 tokens=re.findall(r'\(|\)|\.split|\.leaf|part\d+|\d+',line)
 assert ''.join(tokens)==''.join(line.split())
 it=iter(tokens)
 def parse():
  t=next(it)
  if t=='.leaf':return None
  if t in trees:return trees[t]
  assert t=='(' and next(it)=='.split'
  v=int(next(it))+1;yes=parse();no=parse();assert next(it)==')'
  return (v,yes,no)
 trees[name]=parse();assert next(it,None) is None
guards=[]
def traverse(t,g):
 if t is None:guards.append(tuple(g));return
 v,y,n=t;traverse(y,g+[v]);traverse(n,g+[-v])
traverse(trees['historicalTree'],[]);assert len(guards)==2191
count=0
for c,hs in proof['steps']:
 falsified=set(c);assert len(falsified)==len(c) and not falsified.intersection(-l for l in c)
 assert hs
 for pos,h in enumerate(hs):
  assert 1<=h<=len(db)
  row=db[h-1];assert all(-x not in falsified for x in row)
  free=[x for x in row if x not in falsified]
  if not free:assert pos==len(hs)-1;break
  assert len(free)==1 and pos<len(hs)-1
  falsified.add(-free[0])
 else:raise ValueError('missing conflict')
 count+=len(hs);db.append(tuple(c))
assert len(db)-21602==proof['step_count'] and count==proof['hints']
for r in proof['targets']:
 target=r['proved_literal'];g=guards[r['canonical_id']]
 if target is None:assumed=set(g)
 else:
  assert target not in g and -target not in g
  assumed=set(g)|{-target}
 block=db[r['clause_id']-1]
 assert r['clause_id']>21602 and all(-l in assumed for l in block)
print(json.dumps({'global_RUP_steps':len(db)-21602,'positive_hints':count,'guard_exclusions':sum(r['proved_literal'] is None for r in proof['targets']),'forced_literals':sum(r['proved_literal'] is not None for r in proof['targets']),'formula_sha256':sha(raw),'canonical_lean_trie_git':git(text)}))
