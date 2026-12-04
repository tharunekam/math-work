"""Seal the validated finite proof packet after a successful locked replay."""
import hashlib
import json
import subprocess
from pathlib import Path

here = Path(__file__).resolve().parent
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
proofs = ['Arithmetic.lean','RainbowCore.lean']
support = ['Audit.lean','KernelReplay.lean','COVER.md','README.md','replay.sh','run-lean.sh','seal.py','check_grounding.py','input-receipt.json']
checks = ['toolchain.log','grounding.log']
for module in ['Arithmetic','RainbowCore','Audit','KernelReplay']:
    assert (here / f'{module}.exit').read_text().strip() == '0'
    checks.extend([f'{module}.log',f'{module}.exit'])
assert (here/'KernelReplay.log').read_text().strip() == 'Replayed the declarations of Arithmetic and RainbowCore against their imports.'
for p in proofs:
    s=(here/p).read_text()
    assert all(t not in s for t in ['sorry','native_decide','macro ','axiom ','unsafe ','admit'])
axioms=['propext','Classical.choice','Quot.sound']
audit=(here/'Audit.log').read_text()
lines=[x for x in audit.splitlines() if 'depends on axioms' in x]
assert len(lines)==2
for x in lines:
    assert set(x.split('[')[-1].rstrip(']').split(', '))<=set(axioms)
packet={
    'status':'kernel_checked_research_lemma','original':'mo-364725','original_status':'open','official_catalog_checker_run':False,
    'declaration':'W01MO364725.RainbowCore.unit_minor','arithmetic_declaration':'W01MO364725.RainbowCore.arithmetic_cover',
    'scope':'Six fixed 4-by-4 minors cover the literal ten-column chart for each of two forced tetrahedron patterns, with the signed integral cut bounds and the stated nontrivial middle split. Lean establishes a determinant of 1 or -1 using four strictly increasing column indices. The geometric construction and unrestricted original target are separate.',
    'lean_version':(here/'toolchain.log').read_text().strip(),
    'mathlib_commit':'0df444a360eaa60ab8c11dca51a86af692955474','formal_conjectures_commit':'9097e2f90e66d2f6244209cb1c07f7120d17ec53',
    'initial_lock':'Initial source probes received owner-wrapper shared-lock timeout exit 75. This receipt applies only to the subsequent successful replay.',
    'source_sha256':{p:sha(here/p) for p in proofs},
    'compiled_module_sha256':{p:sha(here/p) for p in ['Arithmetic.olean','RainbowCore.olean']},
    'audit_lines':lines,'input_receipt_sha256':sha(here/'input-receipt.json'),
    'case_counts':[288,288],'fixed_minors':6,'grounding':(here/'grounding.log').read_text().strip(),
    'commands':['bash run-lean.sh --version','bash run-lean.sh -o Arithmetic.olean Arithmetic.lean','bash run-lean.sh -o RainbowCore.olean RainbowCore.lean','bash run-lean.sh Audit.lean','bash run-lean.sh KernelReplay.lean','python check_grounding.py'],
    'file_sha256':{p:sha(here/p) for p in proofs+support+checks},
}
(here/'receipt.json').write_text(json.dumps(packet,indent=2)+'\n')
paths=sorted(proofs+support+checks+['receipt.json'])
(here/'SHA256SUMS').write_text(''.join(f'{sha(here/p)}  {p}\n' for p in paths))
name='rainbow-core-lean.tar.gz'
subprocess.run(['tar','--sort=name','--mtime=@0','--owner=0','--group=0','--numeric-owner','-czf',name,*sorted(paths+['SHA256SUMS'])],cwd=here,check=True)
(here/'archive.sha256').write_text(f'{sha(here/name)}  {name}\n')
