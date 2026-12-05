"""Extract the candidate's original outer proof and verify its unique symbolic terminal board."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path
import re

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("candidate",type=Path);parser.add_argument("work",type=Path);parser.add_argument("out",type=Path)
a=parser.parse_args();out=a.out.resolve();out.mkdir(exist_ok=True,parents=True);w=a.work.resolve()
raw=lzma.decompress(a.candidate.read_bytes());h=lambda x:hashlib.sha256(x).hexdigest()
assert h(raw)=="6db3ea72e7c23ba2cc27c8c5fb75df26300a54f15cb49826a419147b9a11f4da" and len(raw)==402827
source=raw.decode();physical=a.candidate.parent.resolve()
def core(s):
    return "\n".join(l for l in s.splitlines() if not l.startswith(("import ","#print axioms ")) and l.strip())
dependencies={}
for name in ["Common","Tape","Carry","GlobalInitial"]:
    rec=json.loads((physical/(name+".json")).read_bytes())
    obj=(w/(name+".olean")).read_bytes();src=(w/(name+".lean")).read_bytes()
    assert rec["exit"]==0 and rec["source_sha256"]==h(src) and rec["olean_sha256"]==h(obj)
    assert core(src.decode()) in core(source),name
    dependencies[name]=dict(source_sha256=h(src),olean_sha256=h(obj))
start=source.index("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\ndef b1 := advance initial ")
end=source.index("end W40WaveTape\n",start)
chain=source[start:end]
regexp=r'def b(\d+) := advance (initial|b\d+) (\d+) (\d+) \(by\n  refine ⟨\?v,\?e⟩\n  case e => conv => lhs; reduce\)'
matches=list(re.finditer(regexp,chain))
assert len(matches)==260
for i,m in enumerate(matches,1):assert int(m[1])==i and m[2]==('initial' if i==1 else 'b'+str(i-1))
symbolic=re.sub(regexp,lambda m:f'def b{m[1]} := advance {m[2]} {m[3]} {m[4]} ⟨_,rfl⟩',chain)
semantic='''import Carry
namespace W40WaveTape
open W40PackedBoard W40Joint W40SharedWorlds
/-- Normalization may change the representation, but the type forces its exact result board. -/
theorem advance_value {rs : List Region} (old : State rs) (page length : Nat)
    (new : {b : Board // sweep ((W40RiceTape.span page length).map read) mask old.val = b}) :
    (advance old page length new).val = sweep ((W40RiceTape.span page length).map read) mask old.val :=
  new.property.symm

theorem advance_unique {rs : List Region} (old : State rs) (page length : Nat)
    (x y : {b : Board // sweep ((W40RiceTape.span page length).map read) mask old.val = b}) :
    advance old page length x = advance old page length y := by
  apply Subtype.ext
  exact x.property.symm.trans y.property

'''
(out/'RetimedStages.lean').write_text(semantic+symbolic+'end W40WaveTape\n#print axioms W40WaveTape.advance_unique\n#print axioms W40WaveTape.b260\n')
outer=source[end+len("end W40WaveTape\n"):source.index("theorem W40FullCover.exactTarget",end)].strip()+'\n'
assert "def closed := (conflicts W40WaveTape.b260.val 1040 &&& W40WaveTape.mask) == W40WaveTape.mask" in outer
(out/'RetimedOuter.lean').write_text('import RetimedStages\n'+outer+'#print axioms W40FullCover.cover\n')
canonical=source[source.index("theorem W40FullCover.exactTarget",end):].split('\n',1)[0]
assert canonical.endswith(':= W40FullCover.cover passes')
exact=source.splitlines()[0]+'\nimport RetimedOuter\n\n/-! The original finite H1 goal follows from the last normalized board test. -/\n\n'+canonical+'\n\n'
exact+='''theorem W40RetimedOuter.exactTarget
    (closed : ((W40PackedBoard.conflicts W40WaveTape.b260.val 1040 &&& W40WaveTape.mask) == W40WaveTape.mask) = true) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  W40FullCover.exactTarget closed
#print axioms W40RetimedOuter.exactTarget
'''
(out/'RetimedCanonical.lean').write_text(exact)
meta=dict(source_bytes=len(raw),candidate_sha256=h(raw),archive_sha256=h(a.candidate.read_bytes()),compiled_dependency_modules=dependencies,stages=len(matches),original_stage_sha256=h(chain.encode()),unchanged_outer_sha256=h(outer.encode()),stages_with_identical_pages_lengths=True,final_original_checker=source[source.index('def checked : PLift (closed = true)',source.index(canonical)):].strip(),sole_premise='((W40PackedBoard.conflicts W40WaveTape.b260.val 1040 &&& W40WaveTape.mask) == W40WaveTape.mask) = true')
(out/'source-binding.json').write_text(json.dumps(meta,indent=2)+'\n')
