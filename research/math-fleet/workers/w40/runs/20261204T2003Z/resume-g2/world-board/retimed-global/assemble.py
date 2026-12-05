"""Assemble a staged geometric H1 proof using the shorter replay and original geometric clauses."""
from pathlib import Path
import argparse,json,lzma,hashlib
p=argparse.ArgumentParser(description=__doc__);p.add_argument('base',type=Path);p.add_argument('rice',type=Path);p.add_argument('pool',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
s=lzma.decompress(a.base.read_bytes()).decode();assert hashlib.sha256(s.encode()).hexdigest()=='1837fb98288861769159542083ac3e81adcc858b4d6eadcf203fe4bb774dc68c'
ids=sorted(map(int,a.pool.read_text().split()));assert len(ids)==8779 and len(set(ids))==8779
def clean(t):return '\n'.join(x for x in t.splitlines() if not x.startswith(('import ','#print axioms ')))+'\n'
words=[sum(v<<(16*i) for i,v in enumerate(ids[k:k+16])) for k in range(0,len(ids),16)]
pages=[words[i:i+32] for i in range(0,len(words),32)]
ords=''.join(f'private def rank{i} : Array Nat := #['+','.join(hex(v) for v in row)+']\n' for i,row in enumerate(pages))+'def ranks : Array (Array Nat) := #['+','.join('rank'+str(i) for i in range(len(pages)))+']\n'
ords+='''
def original (j : Nat) :=
  let w := (((ranks[j/512]?).getD #[])[j/16%32]?).getD 0
  (w >>> (16*(j%16)))%65536
def read (j : Nat) := rule (original j)
theorem tableModels {h : Coloring} (pk : W40Coloring.Packet h) (hn : ¬ W40Coloring.Outcome h)
    (hu : W40Rules.UnitsHold h W40Rules.fixedUnits) (j : Nat) :
    modelsClause (fun n => W40Rules.atomValue h (W40GuardedRows.decode n)) (read j) := rule_ok pk hn hu _
'''
k=s.index('private def rowPage0');l=s.index('def members :=',k);s=s[:k]+ords+s[l:]
i=s.index('namespace W40TrieUpdate');j=s.index('namespace W40WaveTape',i)
s=s[:i]+clean((a.rice/'Rice.lean').read_text())+s[j:]
i=s.index('def pageNumbers ');j=s.index('def advance ',i);s=s[:i]+s[j:]
s=s.replace('(w page length : Nat)','(page length : Nat)').replace('W40TrieFastSweep.sweepFast ((pageNumbers w page length).map read)','sweep ((W40RiceTape.span page length).map read)').replace('← new.property,W40TrieFastSweep.sweepFast_eq','← new.property').replace('(audit : Audited) ','').replace('tableModels audit pk','tableModels pk')
i=s.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\ndef b1 :=');j=s.index('end W40WaveTape',i)
groups=json.loads((a.rice/'groups.json').read_bytes());code=''
for ix,(start,count) in enumerate(groups,1):
 old='initial' if ix==1 else 'b'+str(ix-1)
 code+=f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\ndef b{ix} := advance {old} {start} {count} (by\n  refine ⟨?v,?e⟩\n  case e => conv => lhs; reduce)\n'
s=s[:i]+code+s[j:];s=s.replace('W40WaveTape.b378','W40WaveTape.b'+str(len(groups))).replace('def Passed := Audited ∧ closed = true','def Passed := closed = true').replace('result low verified.1','result low').replace(' verified.2 hp hq',' verified hp hq')
i=s.index('theorem W40FullCover.exactTarget');b=s.index('namespace W40Joint',i);e=s.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\ndef checked',b);s=s[:b]+'namespace W40Joint\n'+s[e:]
s=s.replace('⟨W40Joint.audited,W40Joint.checked.down⟩','W40Joint.checked.down')
assert 'Audited' not in s and 'sweepFast' not in s and 'rowPage' not in s and 'pageNumbers' not in s and len(s.encode())<524288
a.out.mkdir(exist_ok=True,parents=True);(a.out/a.base.name).write_bytes(lzma.compress(s.encode()));meta=dict(source_sha256=hashlib.sha256(s.encode()).hexdigest(),source_bytes=len(s.encode()),stages=len(groups),visits=52664,geometric_rows=8779,worlds=17329)
(a.out/'source.json').write_text(json.dumps(meta,indent=2)+'\n');print(meta)
