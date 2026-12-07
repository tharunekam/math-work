"""Certify the profiled residual-primality cache in short intervals, then insert its proved lookup."""
from pathlib import Path
import hashlib,json,re
here=Path(__file__).resolve().parent
current=(here/'Isolated.lean').read_text()
original=(here/'PriorLifted.lean').read_text()
h=lambda s:hashlib.sha256(s.encode()).hexdigest()
assert h(current)=='5f3dc0034212049690fc77bd1260ac30e35c9ddeb4c794a9bb46e3964567e05f'
assert h(original)=='e0cd8ed24b8d89ee91226847d30bf059c89cceaa27309f23dcfa2ac56641ea33'
a=original.index('private def compEntries :')
b=original.index('set_option maxRecDepth 32768 in',a)
c=original.index('private def cachedResidual (q :',b)
d=original.index('private def eFor (',c)
cache=original[a:b]
glue="""
private abbrev Block (s n : ℕ) : Prop :=
  (List.range n).all (fun j => compEntryCorrect (s+j)) = true

private def B (s n : ℕ) (h : PLift (Block s n) := by
    constructor
    set_option maxRecDepth 32768 in
      set_option maxHeartbeats 120000000 in decide +kernel) : PLift (Block s n) := h

private theorem more {s n : ℕ} (prior : ∀ i<s, compEntryCorrect i = true)
    (block : PLift (Block s n)) : ∀ i<s+n, compEntryCorrect i = true := by
  intro i hi
  by_cases small : i<s
  · exact prior i small
  · have bound : i-s<n := by omega
    have passed := List.all_eq_true.mp block.down (i-s) (List.mem_range.mpr bound)
    have index : s+(i-s)=i := by omega
    simpa only [index] using passed

namespace ResidualBlocks
noncomputable section
"""
pieces=[]
for k in range(0,1279,64):
 n=min(64,1279-k)
 pieces.append([k,n]);glue+=f'def c{k} := B {k} {n}\n'
glue+='end\nend ResidualBlocks\n\n'
for k,n in pieces:
 prior='(by intro i hi; omega)' if k==0 else f'ok{k}'
 glue+=f'private theorem ok{k+n} : ∀ i<{k+n}, compEntryCorrect i = true :=\n  more (s:={k}) (n:={n}) {prior} ResidualBlocks.c{k}\n'
glue+='\n'
tail=original[c:d]
old='List.all_eq_true.mp compTableCorrect i (List.mem_range.mpr hi)'
assert tail.count(old)==1;tail=tail.replace(old,'ok1279 i hi')
f='private def isComp (q : ℕ) : Bool := or (smallComp q) (w47Residual q)\n\n'
assert current.count(f)==1
s=current.replace(f,cache+glue+tail).replace('simp only [isComp, Bool.or_eq_true] at h','simp only [isComp, cachedResidual_agrees, Bool.or_eq_true] at h')
assert s.count('cachedResidual_agrees, Bool.or_eq_true')==1
(here/'CachedIsolated.lean').write_text(s)
chunk=s[s.index('private def primList :'):s.index('private def eFor (')]
pilot='module\nimport Init\npublic section\nnamespace MathFleet.W406.ResidualBlocksPilot\n'+chunk.replace('ℕ','Nat')+'\n#print axioms cachedResidual_agrees\nend MathFleet.W406.ResidualBlocksPilot\n'
(here/'CachedResidualPilot.lean').write_text(pilot)
bits=s.encode()
summary={'source_bytes':len(bits),'source_blob':hashlib.sha1(f'blob {len(bits)}\0'.encode()+bits).hexdigest(),'source_sha256':h(s),'proof_chunks':pieces,'bucket_count':1279,'baseline':h(current),'source_table':h(cache),'pilot_sha256':h(pilot),'height_pruning_included':False,'source_limit':524288}
assert len(bits)<=524288
(here/'cached-isolated.json').write_text(json.dumps(summary,indent=2)+'\n')
print(summary['source_bytes'],summary['source_blob'],summary['pilot_sha256'])

