"""Assemble the exact inherited proof with compact mod-47 cosets."""
from canonical_fields import bind_registered_fields
from pathlib import Path
import hashlib,json
from assemble_sparse_tree import base,prepare_core,anchor,tree,bare,remove_audits,paired_numeral
root=base.ROOT
wordsrc=(root/'Owner36OrbitWords.lean').read_text().removeprefix('import Init\n')
wordsrc+=remove_audits((root/'Owner36OrbitFold.lean').read_text().removeprefix('import Owner36OrbitWords\n'))
struct=base.reference_helpers()+(root/'AnchorMaskCanonical.lean').read_text().removeprefix('import Init\n')
struct+=remove_audits((root/'Owner36SparseCofactors.lean').read_text().removeprefix('import Owner36Anchor\n'))
x=anchor()
x=x.replace('private def sparsePivot (', (root/'WordCandidate.fragment').read_text()+'\nprivate def sparsePivot (')
x=x.replace('candidateMask N s p (Owner36Sparse.exceptions us reject) allowed', 'wordCandidate N s p (Owner36Sparse.exceptions us reject) allowed')
x=x.replace('candidateMask N s p (Owner36Sparse.exceptions us rejected) b)', 'wordCandidate N s p (Owner36Sparse.exceptions us rejected) b)')
x=x.replace('    · rw [candidate_eq]\n      exact reduced','    · apply sub_trans _ (wordCandidate_sound N s p _ b)\n      rw [candidate_eq]\n      exact reduced')
imports='import Mathlib.Data.Nat.Factorization.Basic\nimport Mathlib.Data.Nat.Log\nimport Mathlib.Data.Int.ModEq\n'
tst=imports+base.arithmetic_declarations()+bare(prepare_core()+wordsrc+struct+x[:x.index('private def projected (')]+'end AnchorCertificate\nend A325480Modular\n')
tst+='\nnamespace A325480Modular.AnchorCertificate\n#print axioms sparsePivots_sound\nend A325480Modular.AnchorCertificate\n'
(root/'Owner36WordsTrueAPI.lean').write_text(tst)
base.encode=paired_numeral
addition,groups=base.owner_blocks(base.read_rows())
full=bind_registered_fields(remove_audits(base.source_files()[0]+prepare_core()+wordsrc+(root/'SparseDictionary.fragment').read_text()+struct+x+tree()+'\n'+addition))
out=root/'coset-tree/proofs'/(base.TARGET+'.lean');out.parent.mkdir(parents=True,exist_ok=True);out.write_text(full)
meta=dict(sha256=hashlib.sha256(out.read_bytes()).hexdigest(),bytes=out.stat().st_size,api_sha256=hashlib.sha256(tst.encode()).hexdigest(),groups=len(groups))
(root/'coset-tree/serialization.json').write_text(json.dumps(meta,indent=2)+'\n')
print(meta)
sample_data=(root/'SparsePilotDictionary.fragment').read_text()
sample=imports+base.arithmetic_declarations()+bare(prepare_core()+wordsrc+sample_data+struct+x+tree())
row=base.read_rows()[25,0]
sample+=f'''namespace A325480Modular.AnchorCertificate
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checkedWordOffset : span 36 23 {base.REM} 25 0 1 :=
  span_of (c := {paired_numeral(row)}) (by decide +kernel)
#print axioms checkedWordOffset
end A325480Modular.AnchorCertificate
'''
(root/'Owner36WordsCheckedSample.lean').write_text(sample)
print('checked sample',len(sample.encode()),hashlib.sha256(sample.encode()).hexdigest())
