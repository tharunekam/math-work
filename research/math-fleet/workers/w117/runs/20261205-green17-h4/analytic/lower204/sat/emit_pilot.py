"""Emit an ordinary Lean theorem for a source-bound prefix of a real LRAT dependency graph."""
from pathlib import Path
import argparse,json,hashlib
ap=argparse.ArgumentParser();ap.add_argument('formula',type=Path);ap.add_argument('proof',type=Path);ap.add_argument('out',type=Path);ap.add_argument('--steps',type=int,default=64);cfg=ap.parse_args()
with cfg.formula.open() as f:
 nbase=int(f.readline().split()[3]);base=[list(map(int,x.split()))[:-1] for x in f]
assert len(base)==nbase
inputs=set();derived=[];known=set()
with cfg.proof.open() as f:
 for l in f:
  values=list(map(int,l.split()));g=values[0];cut=values.index(0,1);c=values[1:cut];hs=values[cut+1:-1]
  assert all(h<=nbase or h in known for h in hs)
  inputs.update(h for h in hs if h<=nbase);derived.append((g,c,hs));known.add(g)
  if len(derived)==cfg.steps:break
initial=sorted(inputs);mapping={g:i for i,g in enumerate(initial)};allrows=[base[h-1] for h in initial];ah=[]
for g,c,hs in derived:
 ah.append([mapping[h] for h in hs]);mapping[g]=len(allrows);allrows.append(c)
def ls(xs):return '['+','.join(str(x) for x in xs)+']'
prefix=['import Through','','namespace Green17PrefixPilot','open Green17StaticRup','set_option maxRecDepth 100000','set_option maxHeartbeats 0','',
 'def rows : Array Clause := #[',',\n'.join('  decode '+ls(c) for c in allrows),']','',
 'def refs : Array (List Nat) := #[',',\n'.join('  '+ls(x) for x in ah),']','',
 'def lookup (i : Nat) : Clause := rows[i]?.getD []',
 f'def hints (i : Nat) : List Nat := refs[i-{len(initial)}]?.getD []','',
 f'theorem checked : (List.range\' {len(initial)} {len(derived)}).all (verifiedStep lookup hints) = true := by decide +kernel','',
 f'theorem derived (f : Nat → Bool) (original : ∀ i, i<{len(initial)} → (lookup i).eval f=true) :',
 f'    ∀ i, i<{len(allrows)} → (lookup i).eval f=true := by',
 f'  have ok (i : Nat) (a : {len(initial)}≤i) (b : i≤{len(allrows)-1}) : verifiedStep lookup hints i=true := by',
 '    apply List.all_eq_true.mp checked i',
 '    apply List.mem_range\'_1.mpr;constructor <;> omega',
 f'  intro i hi;exact through lookup hints {len(initial)} {len(allrows)-1} f original ok i (by omega)','',
 '#print axioms checked','#print axioms derived','end Green17PrefixPilot','']
src='\n'.join(prefix);cfg.out.write_text(src)
manifest={'source_sha256':hashlib.sha256(src.encode()).hexdigest(),'base_dimacs_original_one_based':initial,'derived_dimacs_original_one_based':[r[0] for r in derived],'positive_hints':sum(map(len,ah)),'verified_block':len(derived),'source_dependencies':len(initial)}
cfg.out.with_suffix('.json').write_text(json.dumps(manifest,indent=2)+'\n');print(manifest['verified_block'],manifest['source_dependencies'],manifest['positive_hints'],manifest['source_sha256'])
