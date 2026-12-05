"""Produce the 95-case root under the same geometric covering term as the previous kernel proof."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

HERE=Path(__file__).resolve().parent.parent
CANON='OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1'
TARGET='OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1'


def render(out):
    out.mkdir(parents=True,exist_ok=True)
    s=(HERE/'reflection/Reflection.lean').read_text()
    assert s.count('import W40SemanticBase')==1
    (out/'Reflection.lean').write_text(s.replace('import W40SemanticBase','import Colors'))
    (out/'Certificate.lean').write_bytes((HERE/'reflection/Certificate.lean').read_bytes())
    selected=(HERE/'reflection-pairs/Selected61.lean').read_text()
    marker='end W40Ordinal';start=selected.index('namespace W40Ordinal');end=selected.index(marker,start)+len(marker)
    ordinal=(HERE/'ordinal/RuleOrdinal.lean').read_text()
    assert selected[start:end]==ordinal[ordinal.index('namespace W40Ordinal'):ordinal.index(marker)+len(marker)]
    selected=selected[:start].replace('import Certificate','import Certificate\nimport RuleOrdinal\nimport Rules')+selected[end:]
    (out/'Selected61.lean').write_text(selected)
    (out/'HybridCover.lean').write_bytes((HERE/'reflection/HybridCover.lean').read_bytes())
    (out/'CoverLeaf.lean').write_bytes((HERE/'clustered/CoverLeaf.lean').read_bytes())
    roots=(HERE/'reflection/HybridRoot.lean').read_text()
    ids=sorted(re.findall(r'^import W40Leaf(n[0-9]+)$',roots,re.M))
    data=json.loads((HERE/'reflection/hybrid.json').read_bytes())['objectives']['only_unit_pairs']
    assert len(ids)==95 and ids==sorted(data['selected']) and data['unit_pairs']==61
    m=re.search(r'^theorem evidence : Needed Target tree \[\] := (.+)$',roots,re.M)
    witnesses=re.compile(r'need_leaf W40LeafSemantic\.(n[0-9]+)')
    assert sorted(witnesses.findall(m[1]))==ids
    evidence=witnesses.sub(lambda x:'h'+x[1],m[1])
    hypotheses='\n'.join(f'    (h{k} : Needed Target (.leaf true) W40CoverInputs.{k})' for k in ids)
    core=f'''import HybridCover
import CoverInputs

namespace W40CompactRoot
open W40Reflection W40HybridCover W40Coloring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem fromCells
{hypotheses}
    (h : Coloring) : Target h :=
  cover {evidence} h

end W40CompactRoot
#print axioms W40CompactRoot.fromCells
'''
    (out/'CompactRoot.lean').write_text(core)
    imports='\n'.join(f'import W40Compact{k}' for k in ids)
    proofs='\n'.join(f'    (W40CoverInputs.use{k} W40Scheduled_{k}.outcome)' for k in ids)
    exact=f'''import {CANON}
import CompactRoot
{imports}

/-! The 95 compact geometric cases and 61 reflected pairs prove the original Erdős 107 reduction target. -/

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem W40CompactHybrid.solution : {TARGET} :=
  W40CompactRoot.fromCells
{proofs}

#print axioms W40CompactHybrid.solution
'''
    (out/'CompactCanonical.lean').write_text(exact)
    return {p.name:sha256(p.read_bytes()).hexdigest() for p in sorted(out.glob('*.lean'))}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('out',type=Path)
    a=p.parse_args();print(json.dumps(render(a.out),indent=2))
