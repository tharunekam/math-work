"""Reuse the checked canonical 22,500-pair cover on the byte-identical geometric base, with the new original rows."""
import argparse,hashlib,json,lzma,re
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ['candidate','original_common','shared_common','previous_outer','out']:p.add_argument(k,type=Path)
a=p.parse_args();o=a.out.resolve();a0=a.candidate.resolve();p0=a0.parent;src=lzma.decompress(a0.read_bytes()).decode()
orig=a.original_common.read_text();shared=a.shared_common.read_text();prior=a.previous_outer.read_text()
first=orig[:orig.index('private def rank0')];assert first==shared[:shared.index('private def rowPage0')]
members='def members := (List.range 1899).map regionAt';assert members in orig and members in shared
region=src[src.index('private def rank0'):src.index(members,src.index('private def rank0'))]
assert region==orig[orig.index('private def rank0'):orig.index(members)]
o.mkdir(exist_ok=True,parents=True)
(o/'RetimedOriginalRows.lean').write_text('import Common\nnamespace W40RetimedOriginalRows\nopen W40PackedBoard W40Coloring W40SharedGeometry\n'+region+'end W40RetimedOriginalRows\n#print axioms W40RetimedOriginalRows.tableModels\n')
rice=src[src.index('namespace W40RiceTape'):src.index('end W40RiceTape')+len('end W40RiceTape')]
(o/'RetimedRice.lean').write_text('import Common\n'+rice+'\n')
origcarry=(p0/'Carry.lean').read_text();numsrc=origcarry.replace('import Tape','import RetimedRice\nimport RetimedOriginalRows')
body=re.sub(r'\b(read|tableModels)\b',lambda m:'W40RetimedOriginalRows.'+m[0],numsrc)
(o/'RetimedOriginalCarry.lean').write_text(body)
st=(p0/'outer/RetimedStages.lean').read_text().replace('import Carry','import RetimedOriginalCarry')
st=st.replace('.map read)', '.map W40RetimedOriginalRows.read)')
(o/'RetimedSharedStages.lean').write_text(st)
gen=src[src.index('namespace W40FullCover'):src.index('theorem W40FullCover.exactTarget')]
gen=gen.replace('namespace W40FullCover','namespace W40BoundCover').replace('end W40FullCover','end W40BoundCover').replace('(passes : Passed)','(passes : W40BoundPairs.Passed)').replace('exact pair_target ','exact W40BoundPairs.pair_target ').replace('apply pair_target ','apply W40BoundPairs.pair_target ')
assert gen.strip() in prior
link='''import RetimedSharedStages
import WaveOuter
namespace W40RetimedOuter
open W40PackedBoard W40Joint W40FullPairs W40Coloring W40Reflection W40PairData
set_option maxRecDepth 131072
def closed := (conflicts W40WaveTape.b260.val 1040 &&& W40WaveTape.mask) == W40WaveTape.mask
theorem sufficient (ok : closed = true) : W40BoundPairs.Passed := by
  intro i low h hp hq
  exact W40WaveTape.result low W40WaveTape.b260 ok hp hq
theorem cover (ok : closed = true) (h : Coloring) : Target h :=
  W40BoundCover.cover (sufficient ok) h
end W40RetimedOuter
#print axioms W40RetimedOuter.cover
'''
(o/'RetimedSharedLink.lean').write_text(link)
imp=src.splitlines()[0];(o/'RetimedSharedCanonical.lean').write_text(imp+'\nimport RetimedSharedLink\n\n/-! The retimed original-row certificate discharges the finite Erdős 107 goal upon its terminal conflict test. -/\n\ntheorem W40RetimedOuter.exactTarget\n    (closed : ((W40PackedBoard.conflicts W40WaveTape.b260.val 1040 &&& W40WaveTape.mask) == W40WaveTape.mask) = true) :\n    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := W40RetimedOuter.cover closed\n#print axioms W40RetimedOuter.exactTarget\n')
h=lambda s:hashlib.sha256(s.encode()).hexdigest()
meta=dict(candidate=h(src),shared_geometric_prefix_bytes=len(first.encode()),shared_geometric_prefix_sha256=h(first),members=members,original_row_table_sha256=h(region),original_rice_sha256=h(rice),outer_after_only_explicit_names_sha256=h(gen),previous_outer_sha256=h(prior),only_new_row_namespace='W40RetimedOriginalRows',new_row_interpretation='W40SharedGeometry.rule (W40RetimedOriginalRows.original j)',imported_older_cached_table_used_by_transfer=False)
(o/'shared-proof-binding.json').write_text(json.dumps(meta,indent=2)+'\n')
