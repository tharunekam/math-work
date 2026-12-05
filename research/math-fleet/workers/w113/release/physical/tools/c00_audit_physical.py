"""Independently verify the partition, verbatim regional certificates and original hypotheses."""
from pathlib import Path
from collections import Counter
import sys,re,json,hashlib,os
cell=int(sys.argv[1]);stage=Path(sys.argv[2]).absolute()
release=Path(__file__).resolve().parent;ws=release.parents[1]
negative_source=os.environ.get('VEGA_NEGATIVE00_SOURCE')
mod='C00Subtree2' if negative_source else f'C{cell:02}';ns='W113Vega13.'+mod
source_path=Path(negative_source) if negative_source else ws/'vega113-compute/hosted-cells'/mod/f'H1Cell{cell:02}.lean'
source=source_path.read_text()
def h(b):return hashlib.sha256(b).hexdigest()
def blocks(s):
 for m in re.finditer(r'^namespace '+re.escape(ns)+r'\.N(\d+)\n[\s\S]*?^end '+re.escape(ns)+r'\.N\1$',s,re.M):
  cleaned=re.sub(r'^set_option (?:maxRecDepth 100000|maxHeartbeats 0) in\n','',m[0],flags=re.M)
  yield int(m[1]),h(cleaned.encode())
def indexed(s,pat):
 return {int(m[1]):m[0] for m in re.finditer(pat,s,re.M)}
def contexts(s):return indexed(s,r'^def t(\d+) := .+$')
def rows(s):return indexed(s,r'^def l(\d+) : Linear 13 := .+$')
def joins(s):return indexed(s,r'^theorem solve(\d+) : [^\n]+$')
prior_context=''
if negative_source:
 prior_context=re.search(r'^def domain0 := [\s\S]*?^def domain2 := [^\n]+$',source,re.M)[0]
 stages=re.findall(r'^def stage\d : Linear 13 := !\[([^\]]+)\]',prior_context,re.M)
 seven={2,3,5,7,8,10,11}
 assert list(map(int,stages[0].split(',')))==[1]*13 and list(map(int,stages[1].split(',')))==[1-2*int(i in seven) for i in range(13)]
ctx=contexts(source);row=rows(source);join=joins(source);frozen=dict(blocks(source));source_sha=h(source.encode());del source
edges={};parent={}
for n,line in ctx.items():
 if n==0:continue
 m=re.fullmatch(r'def t\d+ := AffineClosure\.(negative|positive) t(\d+) l(\d+)',line)
 assert m and m[2]==m[3];up=int(m[2]);sign=m[1]=='positive';edges.setdefault(up,{})[sign]=n;parent[n]=up
assert set(edges)==set(row) and all(len(e)==2 for e in edges.values()) and set(frozen)==set(ctx)-set(edges) and set(ctx)==set(join)
masks={}
for n,l in row.items():
 v=list(map(int,re.search(r'!\[([^]]+)\]',l)[1].split(',')));assert len(v)==13 and set(v)<={-1,1}
 masks[n]=sum(1<<i for i,k in enumerate(v) if k>0)
mass_prefix=cell==0 and masks.get(0)==8191
start=edges[0][True] if mass_prefix else 0
manifest=json.loads((stage/f'{mod}-physical-files.json').read_bytes())
byid={(Path(a['file']).stem,a['file'].split('/')[0]):a for a in manifest};assert len(manifest)==len(byid)
root='Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1.R1.H'+str(cell//4+1)+'.R1'
if negative_source:root+='.H4.R1'
input_root=release/'original00' if negative_source else release
parent_text=(input_root/'reductions'/(root+'.lean')).read_text()
root_number=2 if negative_source else 4
def hypotheses(s):
 return {int(m[1]):m[2].strip() for m in re.finditer(r'^def H(\d+) : Prop :=\n(.*?)(?=\n\n(?:def H|theorem main))',s,re.M|re.S)}
base=hypotheses(parent_text)[root_number]
seen=Counter();vis=set();maximum=0
def below(i):
 todo=[i];res=set()
 while todo:
  j=todo.pop();assert j not in res;res.add(j);todo.extend(edges.get(j,{}).values())
 return res
def follow(path):
 i=start;old=[0] if mass_prefix else []
 for mask,sg in path:
  assert mask==masks[i] and type(sg) is bool;old.append(i);i=edges[i][sg]
 return i,old
def visit(tid,path):
 global maximum
 i,anc=follow(path);a=byid.get((tid,'proofs')) or byid.get((tid+'.R1','reductions'))
 assert a and a['node']==i and a['signed_path']==path and a['file'] not in vis
 vis.add(a['file']);p=stage/a['file'];raw=p.read_bytes();s=raw.decode()
 assert len(raw)==a['source_bytes']<=524288 and h(raw)==a['sha256']
 if a['file'].startswith('proofs/'):
  nsid=tid.rsplit('.H',1)[0].replace('.','_');hid=tid.rsplit('.H',1)[1];assert re.search(r'^theorem OMA\.solution : OMA\.R_'+nsid+r'\.H'+hid+r' :=',s,re.M)
  ids=below(i);leaves=ids.intersection(frozen);ls=dict(blocks(s));assert ls=={n:frozen[n] for n in leaves}
  for n in leaves:seen[n]+=1
  assert joins(s)=={n:join[n] for n in ids}
  promised=ids|set(anc);assert contexts(s)=={n:ctx[n] for n in promised}
  assert rows(s)=={n:row[n] for n in promised if n in row}
  assert '  intro w cut ' in s and ' h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI' in s
  if negative_source:
   assert prior_context in s and 'OriginalSevenVertexHalf.valid_seven_region w hw hc (le_of_lt hseven)' in s
  if mass_prefix:
   assert 'using (weights_mass w hw).symm' in s and '∀ j : Fin 13, l0 j = 1' in s
  for (mask,sg),v in zip(path,anc[1:] if mass_prefix else anc):
   assert (f'hpos {mask} (by decide)' if sg else f'hneg {mask} (by decide)') in s
   assert f'eval_mask w {mask} l{v} (by decide +kernel)' in s
  return
 hyps=hypotheses(s);assert set(hyps)==set(range(1,len(hyps)+1)) and 2<=len(hyps)<=4
 covered=[]
 for k,body in hyps.items():
  maximum=max(maximum,len(body));assert len(body)<=2000
  tid1=tid+'.R1.H'+str(k);child=byid.get((tid1,'proofs')) or byid[(tid1+'.R1','reductions')];p1=child['signed_path']
  assert p1[:len(path)]==path and len(path)<len(p1)<=len(path)+2
  guards={True:[],False:[]};stripped=[]
  for line in body.splitlines():
   if line.strip().startswith('let cut :='):
    assert 'm.testBit (match z with | .inl i => i.val | .inr j => 5 + j.val)' in line and 'then w z else -w z' in line
   elif line.strip().startswith('(∀ m ∈'):
    m=re.fullmatch(r'\s*\(∀ m ∈ \((\[[^\]]+\]) : List ℕ\), (0 ≤ cut m|cut m < 0)\) →',line);assert m
    sign=m[2]=='0 ≤ cut m';assert not guards[sign];guards[sign]=json.loads(m[1])
   else:stripped.append(line)
  assert '\n'.join(stripped)==base
  for sg in [True,False]:assert guards[sg]==[m for m,b in p1 if b==sg]
  u,_=follow(p1);covered+=list(set(frozen)&below(u));visit(tid1,p1)
 assert len(covered)==len(set(covered)) and set(covered)==set(frozen)&below(i)
visit(root+'.H'+str(root_number),[])
active=set(frozen)&below(start)
assert not mass_prefix or len(set(frozen)-active)==1
assert len(vis)==len(manifest) and set(seen)==active and all(n==1 for n in seen.values())
out={'cell':cell,'original_lean_sha256':source_sha,'input_manifest_sha256':h(json.dumps([{k:a[k] for k in ('file','node','signed_path','source_bytes','sha256')} for a in manifest],sort_keys=True,separators=(',',':')).encode()),'registered_parent':root+'.H'+str(root_number),'leaf_certificates_matched_verbatim':len(seen),'maximum_copies_per_leaf':max(seen.values()),'original_tree_nodes':len(ctx),'known_total_mass_gate':mass_prefix,'infeasible_mass_normalizer_leaves':len(set(frozen)-active),'reduction_files':sum(a['file'].startswith('reductions/') for a in manifest),'proof_files':sum(a['file'].startswith('proofs/') for a in manifest),'largest_source':max(a['source_bytes'] for a in manifest),'largest_hypothesis_chars':maximum,'uncovered_leaves':0,'overlapping_leaves':0,'stage':'independent source and geometry checks; official Lean kernel results recorded separately'}
(stage/f'{mod}-physical-audit.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,sort_keys=True))
