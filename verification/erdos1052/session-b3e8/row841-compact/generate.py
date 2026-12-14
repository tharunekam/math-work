#!/usr/bin/env python3
"""Compact the already-proved exact Row841 frontier proof without omissions."""
import hashlib
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parent
workspace = root.parent.parent
old = workspace/'h3-work/packed-path-b3e8'
project = root/'project'
project.mkdir(parents=True,exist_ok=True)
ns = 'E1052SessionB3e8.Row841Compact'
module = 'lemmas.E1052SessionB3e8.Row841Compact'
directory = project/Path(module.replace('.','/'))
directory.mkdir(parents=True,exist_ok=True)
def digest(data): return hashlib.sha256(data).hexdigest()
def gitblob(data): return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def put(path,text):
    path.parent.mkdir(parents=True,exist_ok=True)
    assert not path.exists(), 'Refuse to overwrite a prior source attempt: '+str(path)
    path.write_text(text)
def checkfile(path,expected):
    b=path.read_bytes()
    assert digest(b)==expected,(path,digest(b),expected)
    return b.decode()
frozen={
 'Composition.lean':('lemmas/H3ResidualF2f3/Composition.lean','ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b'),
 'Adapter.lean':('lemmas/H3SegmentedF2f3/Adapter.lean','3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f'),
 'Frontier.lean':('lemmas/E1052Session9a73/Frontier.lean','da55bf7859144a00f274f2f4a99508871ff1d549a50602904df2ab6082d128a4')}
for name,(target,h) in frozen.items(): put(project/target,checkfile(old/'inputs'/name,h))
packed=checkfile(old/'PackedPathB3e8.lean','3f86f809433498703da171cb3ff2340b70303ce648528559d2ae8714c09cdf90')
put(project/'PackedPathB3e8.lean',packed)
original=checkfile(old/'inputs/Row841Checkpoints.lean','b0a5b1a63aa409266733145798b26ce75aeba65b84d4ab2ffa67072006d2c579')
inferred=(old/'Row841PackedCheckpointsInferredB3e8.lean').read_text()
packed_paths={int(i):v for i,v in re.findall(r'^def path(\d{3}) := decode (\S+)$',inferred,re.M)}
literal_paths={int(i):v for i,v in re.findall(r'^def path(\d{3}) : Option E1052Session9a73.Path := (.*)$',original,re.M)}
assert set(packed_paths)==set(literal_paths)==set(range(121))
def decode(n):
    if n==0:return None
    out=[]
    while n>=16:out.append((1,n%16));n//=16
    assert n==1
    return out
for i in range(121):
    literal=literal_paths[i]
    pairs=None if literal=='none' else [(int(a),int(b)) for a,b in re.findall(r'\((\d+),(\d+)\)',literal)]
    assert decode(int(packed_paths[i],0))==pairs,i
tree=json.loads((old/'inputs/row841-tree.json').read_text())
assert tree['sha']=='f618ac04225941cb3d7c8375b7378f9a0b391474'
entries={e['path']:e for e in tree['tree']}
segments={}
source_inputs=[]
pattern=re.compile(r'theorem checked(\d{3})\s*:\s*checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 \.sixHoles cut (\d+) root\s+path(\d{3}) \(codeAt (\d+)\) path(\d{3}) \(codeAt (\d+)\) = true := by decide \+kernel')
for p in sorted((old/'inputs/row841').glob('*.lean')):
    b=p.read_bytes()
    assert gitblob(b)==entries[p.name]['sha'] and len(b)==entries[p.name]['size'],p.name
    source_inputs.append({'path':p.name,'bytes':len(b),'sha256':digest(b),'git_blob':gitblob(b)})
    for match in pattern.finditer(b.decode()):
        i,fuel,a,start,bindex,finish=map(int,match.groups())
        assert i not in segments and a==i and bindex==i+1
        assert start==min(32*i,3837) and finish==min(32*(i+1),3837)
        assert fuel==finish-start
        segments[i]={'fuel':fuel,'start':start,'finish':finish,'source':p.name}
assert set(segments)==set(range(120))
assert sum(x['fuel'] for x in segments.values())==3837
constant_start=original.index('def cell : Nat :=')
constant_end=original.index('def path000')
constants=original[constant_start:constant_end]
cell=re.search(r'^def cell : Nat := (\S+)$',original,re.M)[1]
header='''/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
'''
defs='import lemmas.E1052Session9a73.Frontier\nimport PackedPathB3e8\n\n'+header+'\nnamespace '+ns+'\nopen E1052Session9a73 H3ResidualF2f3\n\n'+constants
defs+='def pathData : List Nat := [\n  '+',\n  '.join(', '.join(packed_paths[i] for i in range(a,min(a+6,121))) for a in range(0,121,6))+'\n]\n'
defs+='''def path (i : Nat) : Option E1052Session9a73.Path :=
  E1052SessionB3e8.PackedPath.decode (pathData.getD i 0)
def steps (i : Nat) : Nat := min (32 * i) 3837
def fuel (i : Nat) : Nat := steps (i + 1) - steps i
def check (i : Nat) : Bool :=
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut
    (fuel i) root (path i) (codeAt (steps i))
    (path (i + 1)) (codeAt (steps (i + 1)))
def Claims (first : Nat) : Nat → Prop
  | 0 => True
  | count + 1 => check first = true ∧ Claims (first + 1) count

theorem claims_preserve_frontier (first count : Nat) (h : Claims first count) :
    R (path first) (codeAt (steps first)) =
      R (path (first + count)) (codeAt (steps (first + count))) := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih =>
    have step := checkCachedFrontierSegment_preserves_residual
      WitegSingleExceptions.filter 10321 53 .sixHoles cut (fuel first) root
      (path first) (codeAt (steps first))
      (path (first + 1)) (codeAt (steps (first + 1))) h.1
    exact step.trans (by
      simpa only [R, Nat.add_assoc, Nat.add_comm 1 count] using ih (first + 1) h.2)

#print axioms claims_preserve_frontier
end '''+ns+'\n'
put(directory/'Defs.lean',defs)
guards='import '+module+'.Defs\n\n'+header+'\nnamespace '+ns+'.InputGuard\nopen '+ns+'\n\n'
guard_names=[]
for i in range(121):
    name=f'path{i:03d}_exact'
    guards+=f'theorem {name} : path {i} = {literal_paths[i]} := by decide +kernel\n'
    guards+=f'#print axioms {name}\n'
    guard_names.append(ns+'.InputGuard.'+name)
for i in range(120):
    x=segments[i];name=f'parameters{i:03d}_exact'
    guards+=f'theorem {name} : steps {i} = {x["start"]} ∧ steps {i+1} = {x["finish"]} ∧ fuel {i} = {x["fuel"]} := by decide +kernel\n'
    guards+=f'#print axioms {name}\n'
    guard_names.append(ns+'.InputGuard.'+name)
guards+=f'theorem cell_exact : cell = {cell} := rfl\n#print axioms cell_exact\nend '+ns+'.InputGuard\n'
guard_names.append(ns+'.InputGuard.cell_exact')
put(directory/'InputGuard.lean',guards)
for b in range(15):
    text='import '+module+'.Defs\n\n'+header+'\nnamespace '+ns+'\n'
    text+=f'theorem block{b:02d} : Claims {8*b} 8 := by\n  repeat\' apply And.intro\n  all_goals first | exact True.intro | decide +kernel\n\n#print axioms block{b:02d}\nend '+ns+'\n'
    put(directory/f'Block{b:02d}.lean',text)
final_original=(old/'inputs/row841/Final.lean').read_text()
start=final_original.index('private theorem finish_frontier')
end=final_original.index('/-- Every segment participates')
finish='\n'.join('import '+module+f'.Block{i:02d}' for i in range(15))+'\n\n'+header+'\nnamespace '+ns+'\nopen E1052Session9a73 WitegForest WitegNumericInstructions WitegRejectedCover H3ResidualF2f3\n\n'
finish+=final_original[start:end]
finish+='theorem complete_frontier : R (path 0) (codeAt (steps 0)) =\n    R (path 120) (codeAt (steps 120)) := by\n  calc\n'
for i in range(15):
    left='R (path 0) (codeAt (steps 0))' if i==0 else '_'
    finish+=f'    {left} = R (path {8*(i+1)}) (codeAt (steps {8*(i+1)})) :=\n      claims_preserve_frontier {8*i} 8 block{i:02d}\n'
tail=final_original[final_original.index('theorem residual_closed :'):final_original.index('\nend E1052Session9a73.Row841')]
tail=tail.replace('path000','(path 0)').replace('path120','(path 120)')
tail=tail.replace('(codeAt 0) (codeAt 3837) rfl rfl initial_code terminal_code complete_frontier', '(codeAt 0) (codeAt 3837) (by decide +kernel) (by decide +kernel) initial_code terminal_code complete_frontier')
finish+='\n'+tail+'\n'
final_names=['position','configuration_valid','base_positive','cutoff_gt_four','denominator_positive','initial_code','terminal_code','complete_frontier','residual_closed','accepted','closed']
for n in final_names:finish+='#print axioms '+n+'\n'
finish+='end '+ns+'\n'
put(directory/'Final.lean',finish)
guard='import '+module+'.Final\n\n'+header+'\nnamespace '+ns+'.OriginalGuard\nopen WitegForest WitegNumericInstructions WitegRejectedCover\n'
guard+=f'theorem position_exact : sixHoleRows[32]? = some 10321 ∧ sixHolesCells[32]? = some {cell} := {ns}.position\n'
guard+=f'theorem accepted_exact : test .sixHoles 10321 {cell} = true := {ns}.accepted\n'
guard+=f'theorem closed_exact : (searchMode 10321 53 .sixHoles).unresolved = 0 := {ns}.closed\n'
for n in ['position_exact','accepted_exact','closed_exact']:guard+='#print axioms '+n+'\n'
guard+='end '+ns+'.OriginalGuard\n'
put(directory/'OriginalGuard.lean',guard)
manifest={'schema':'e1052-row841-compact-block-source-v1','session_id':'sess-20261214-0606-b3e8',
 'original_source_tree':tree['sha'],'original_actual_run':49235246875,'original_segments':segments,
 'source_inputs':source_inputs,'original_action_count':3837,'original_explicit_digits':3833,
 'trailing_zero_opcodes_retained':4,'source_status':'SOURCE_ONLY','row841_already_proved':True,
 'new_row_closures_supplied':0,'full_H3_proof':False,'stock_verdict':None,
 'namespace':ns,'module_prefix':module,
 'input_guard_axiom_names':guard_names,'final_axiom_names':[ns+'.'+n for n in final_names],
 'sources':[{'path':str(p.relative_to(project)),'bytes':len(p.read_bytes()),'sha256':digest(p.read_bytes()),'git_blob':gitblob(p.read_bytes())} for p in sorted(project.rglob('*.lean'))]}
candidate=[project/'PackedPathB3e8.lean',directory/'Defs.lean']+[directory/f'Block{i:02d}.lean' for i in range(15)]+[directory/'Final.lean']
def flat(p):return ''.join(x for x in p.read_text().splitlines(keepends=True) if not x.startswith('import ')).encode()
manifest['candidate_bytes_excluding_shared_frontier_residual_helpers']=sum(p.stat().st_size for p in candidate)
manifest['candidate_flattened_bytes_excluding_shared_helpers']=sum(len(flat(p)) for p in candidate)
manifest['candidate_flattened_bytes_including_unchanged_shared_helpers']=manifest['candidate_flattened_bytes_excluding_shared_helpers']+sum(len(flat(project/v[0])) for v in frozen.values())
(root/'source-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({k:v for k,v in manifest.items() if k in ('source_status','original_action_count','trailing_zero_opcodes_retained') or k.startswith('candidate_')},indent=2))
