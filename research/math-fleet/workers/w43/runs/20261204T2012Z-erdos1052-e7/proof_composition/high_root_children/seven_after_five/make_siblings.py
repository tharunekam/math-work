#!/usr/bin/env python3
"""Generate source-bound, bounded-size Strong checks for each closed sibling."""
from pathlib import Path
import json,hashlib
r=Path(__file__).resolve().parent
out=r/'generated';out.mkdir(exist_ok=True)
plans=[]

def nat_list(xs):return '['+', '.join(map(str,xs))+']'

def build(q):
 cp=json.loads((r/f'child_{q}/checkpoint.json').read_text());assert cp['status']=='COMPLETE_UNVERIFIED' and not cp['frames']
 rows={}
 for part in cp['sealed_chunks']:
  path=r/f'child_{q}/chunks'/part['file'];assert hashlib.sha256(path.read_bytes()).hexdigest()==part['sha256']
  for line in path.read_text().splitlines():
   rec=json.loads(line);assert rec['id'] not in rows;rows[rec['id']]=rec
 assert len(rows)==cp['closed_nodes'];Xmap={}
 def assign(i,X):
  Xmap[i]=X
  for prime,child in rows[i]['children']:assign(child,[prime]+X)
 assign(0,cp['initial_X']);assert len(Xmap)==len(rows)
 # Each chunk has at most 18 real nodes. A child not fitting its parent's
 # remaining node allowance becomes a cut, computed independently first.
 chunks={}
 def plan(i):
  included={i};frontier=[]
  def fill(j):
   for prime,k in rows[j]['children']:
    if len(included)==18:frontier.append(k);continue
    included.add(k);fill(k)
  fill(i)
  for cut in frontier:plan(cut)
  chunks[i]=(included,frontier)
 plan(0);assert sum(len(v[0]) for v in chunks.values())==len(rows)
 for i,(included,frontier) in chunks.items():
  local=[];intern={}
  def emit(j):
   if j not in included:return '.cut'
   node=rows[j];kids=tuple((prime,emit(k)) for prime,k in node['children']);key=(node['U'],node['V'],kids)
   if key not in intern:
    label='tree'+str(len(intern));intern[key]=label
    branches='['+', '.join(f'({p}, {name})' for p,name in kids)+']'
    local.append(f'def {label} : SharpCert := .node {node["U"]} {node["V"]} {branches}')
   return intern[key]
  tree=emit(i);holes='['+', '.join(f'({nat_list(Xmap[j])}, {rows[j]["N"]})' for j in frontier)+']';X,N=nat_list(Xmap[i]),rows[i]['N'];ns=f'SevenHigh.RealSiblings.P{q}C{i}';name=f'P{q}C{i}'
  body=f'namespace {ns}\nopen SevenHigh\n\n'+'\n'.join(local)+f'\n\ntheorem checked : SevenHighStrong.sharpCheck {holes} 64 {X} {N} {tree} = true := by decide +kernel\n\nend {ns}\n#print axioms {ns}.checked\n'
  proof=f'namespace {ns}\nopen SevenHigh\n\ntheorem excluded {{m : Nat}} {{P : Finset Nat}} (C : Ctx P m) :\n    St P {X} [3] {N} → False := by\n  refine SevenHighStrong.sharpSound C {holes} ?_ 64 {X} {N} {tree} checked\n'
  if not frontier:proof+='  intro A B h\n  simp at h\n'
  else:
   proof+='  intro A B h hs\n  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h\n'
   if len(frontier)>1:
    proof+='  rcases h with '+' | '.join('h'+str(k) for k in frontier)+'\n'
    for k in frontier:proof+=f'  · rcases h{k} with ⟨rfl, rfl⟩\n    exact SevenHigh.RealSiblings.P{q}C{k}.excluded C hs\n'
   else:proof+=f'  rcases h with ⟨rfl, rfl⟩\n  exact SevenHigh.RealSiblings.P{q}C{frontier[0]}.excluded C hs\n'
  proof+=f'\nend {ns}\n#print axioms {ns}.excluded\n';plans.append({'prime':q,'id':i,'name':name,'X':Xmap[i],'N':N,'real_nodes':len(included),'cuts':frontier,'data_body':body,'sound_body':proof})
for q in [17,19,13]:build(q)
header='\n/-! Kernel checks for complete sibling branches of the initial High state. -/\nset_option autoImplicit false\nset_option maxRecDepth 4096\nset_option maxHeartbeats 4000000\n\n'
for plan in plans:(out/(plan['name']+'.lean')).write_text('import SevenHighStrongData\n'+header+plan['data_body'])
(r/'plan.json').write_text(json.dumps(plans,indent=2)+'\n')
print(json.dumps({'chunks':len(plans),'by_prime':{str(q):sum(p['prime']==q for p in plans) for q in [13,17,19]},'real_nodes':sum(p['real_nodes'] for p in plans),'max_chunksize':max(p['real_nodes'] for p in plans),'total_bytes':sum(p.stat().st_size for p in out.glob('*.lean'))}))
