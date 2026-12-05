"""Regenerate every original geometric contradiction directly from the minimum 17 units."""
from pathlib import Path
import argparse,hashlib,json,re,sys
D=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def lits(p):
 return [(int(a)+1)*(1 if b=='true' else -1) for a,b in re.findall(r'\((\d+), (true|false)\)',p)]
def literal(n):return f"({abs(n)-1}, {'true' if n>0 else 'false'})"
def main():
 parser=argparse.ArgumentParser();parser.add_argument('--residual',type=Path,default=D.parent/'input');parser.add_argument('--kernel',type=Path,default=D.parent/'kernel');parser.add_argument('--guards',type=Path,default=D.parent/'extraction/generalized-original-guards.json');parser.add_argument('--out',type=Path,default=D);a=parser.parse_args()
 sys.path.insert(0,str(a.residual));from residual_rup import read_inputs,OriginalFormula
 original,_,_=read_inputs(a.residual/'inputs');oracle=OriginalFormula(original)
 minim=json.loads(a.guards.read_bytes())[1];guard=minim['reduced'];assert len(guard)==17 and minim['case']=='rTTTTT'
 raw=json.loads((a.kernel/'source-binding.json').read_bytes());assert raw['original_cube']==minim['original']
 desc=[]
 for word,m,sign in (('red',2,-1),('blue',16,1)):
  for d in range(1,277//m+1):
   for u in range(278-m*d):
    desc.append(f'.{word} {d-1} {u}');assert list(original[len(desc)-1])==[sign*(u+t*d+1) for t in range(m+1)]
 for d in range(1,140):
  desc.append(f'.pair {d-1}');assert list(original[len(desc)-1])==[-(279-2*d),-(279-d)]
 desc.extend(['.end277','.end276','.witness']);assert len(desc)==len(original)==21602
 assert list(original[-3])==[-278] and list(original[-2])==[-277] and list(original[-1])==list(range(262,277))
 ns='Green17FastPropagation.F6'
 a.out.mkdir(exist_ok=True,parents=True)
 head='import F6Geometry\nnamespace '+ns+'\n'
 (a.out/'F6MinimalCase.lean').write_text(head+'def guard17 : List Lit := ['+', '.join(map(literal,guard))+']\ndef under (extra : List Lit) := extra ++ guard17\nend '+ns+'\n')
 def refute(prefix):
  assert len(set(map(abs,prefix+guard)))==len(prefix)+len(guard)
  cf,why,_=oracle.propagate(guard,prefix)
  assert cf is not None and cf>0
  inventory=list(original)+[(v,) for v in guard];seen=set();hints=[]
  def emit(ix,c=None):
   if ix==0 or ix in seen:return
   seen.add(ix)
   for y in inventory[ix-1]:
    if y!=c:emit(why[-y],-y)
   if ix<=21602:hints.append(ix)
  emit(cf)
  truth=set(prefix+guard)
  for i,ix in enumerate(hints):
   allowed=[l for l in original[ix-1] if -l not in truth]
   if not allowed:return hints[:i+1]
   assert len(allowed)==1,(ix,prefix,allowed);truth.add(allowed[0])
  raise RuntimeError(('no contradiction',cf,prefix))
 allcounts={}; out_hash={}
 for j in range(35):
  base=f'F6Group{j:02}.lean';s=(a.kernel/base).read_text();assert sha(s.encode())==raw['generated'][base]
  tickets={}; proofs=re.findall(r'of_rows \(under \[(.*?)\]\) rows(\d+) \(by decide \+kernel\)',s)
  for branch,ix in proofs:tickets[ix]=refute(lits(branch))
  def substitute(m):
   n=m[1];return f"private def rows{n} : List Row := ["+', '.join(desc[i-1] for i in tickets[n])+']'
  s,n=re.subn(r'private def rows(\d+) : List Origin := \[.*\]',substitute,s)
  assert n==len(proofs)
  s=s.replace('import F6Case','import F6MinimalCase').replace('Green17Bridge.FrontierSix.DPLL.Group',ns+'.FastGroup').replace('open Green17Bridge.Sparse','open Green17FastPropagation').replace('  of_rows ','  by_rows ')
  name=f'FastF6Group{j:02}.lean';(a.out/name).write_text(s);out_hash[name]=sha(s.encode())
  allcounts[j]={'leaves':len(proofs),'geometric_hints':sum(map(len,tickets.values())),'longest':max(map(len,tickets.values()))}
 q=(a.kernel/'F6Closed.lean').read_text();assert sha(q.encode())==raw['generated']['F6Closed.lean']
 q=q[:q.index('theorem historical6_')];q=q.replace('import F6Group','import FastF6Group').replace('namespace Green17Bridge.FrontierSix.DPLL','namespace '+ns).replace('open Green17Bridge.Sparse','open Green17FastPropagation');q=re.sub(r'\bGroup(\d+)\.closed',r'FastGroup\1.closed',q)
 q+='#print axioms closed\nend '+ns+'\n';(a.out/'F6FastClosed.lean').write_text(q)
 total=sum(x['geometric_hints'] for x in allcounts.values());leaves=sum(x['leaves'] for x in allcounts.values())
 assert leaves==559
 result=dict(original_formula_sha256=raw['full_original_formula'],original_frontier_sha256=raw['frontier_sha256'],historical_case='rTTTTT',original_source_certificate_sha256=raw['input_rup_sha256'],old_28_atom_row_visits=45583,minimum_input_guard=guard,leaf_unit_conflicts=leaves,binary_resolutions=558,direct_from_17_original_geometric_rows=total,group_counts=allcounts,group_sources_sha256=out_hash,final_join_sha256=sha(q.encode()))
 (a.out/'direct17-projection.json').write_text(json.dumps(result,indent=2)+'\n')
 print(leaves,total,min(x['geometric_hints'] for x in allcounts.values()),max(x['geometric_hints'] for x in allcounts.values()))
if __name__=='__main__':main()
