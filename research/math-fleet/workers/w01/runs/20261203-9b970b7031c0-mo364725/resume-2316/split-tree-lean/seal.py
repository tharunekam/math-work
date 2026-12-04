"""Write the reproducible manifest for the checked finite lemma."""
import hashlib
import json
import subprocess
from pathlib import Path

here = Path(__file__).resolve().parent
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
sources = ['SplitTree.lean','Audit.lean','KernelReplay.lean','README.md','replay.sh','run-lean.sh','check_grounding.py','seal.py','input-receipt.json']
logs = ['SplitTree.log','Audit.log','KernelReplay.log','grounding.log','toolchain.log','SplitTree.exit','Audit.exit','KernelReplay.exit']
allowed = ['propext','Classical.choice','Quot.sound']
for name in ['SplitTree','Audit','KernelReplay']:
    assert (here/f'{name}.exit').read_text().strip() == '0'
for name in ['SplitTree','Audit']:
    assert (here/f'{name}.log').read_text().strip().endswith('['+', '.join(allowed)+']')
assert (here/'KernelReplay.log').read_text().strip() == 'Replayed the declarations of SplitTree against their imports.'
assert (here/'grounding.log').read_text().startswith('16 assignments; all 512 literal entries and 16 ordered, signed witnesses match')
payload = {
    'status':'kernel_checked_research_lemma',
    'original':'mo-364725',
    'original_status':'open',
    'official_catalog_checker_run':False,
    'declaration':'W01MO364725.SplitTree.unit_minor',
    'theorem_scope':'Four strictly increasing Fin 8 indices give determinant 1 or -1 of four columns of the stated literal integer matrix for every assignment of y,w,hp,hm in {0,1}.',
    'source_sha256':sha(here/'SplitTree.lean'),
    'compiled_module_sha256':sha(here/'SplitTree.olean'),
    'lean_version':(here/'toolchain.log').read_text().strip(),
    'mathlib_commit':'0df444a360eaa60ab8c11dca51a86af692955474',
    'formal_conjectures_commit':'9097e2f90e66d2f6244209cb1c07f7120d17ec53',
    'axioms':allowed,
    'commands':['bash run-lean.sh --version','bash run-lean.sh -o SplitTree.olean SplitTree.lean','bash run-lean.sh Audit.lean','bash run-lean.sh KernelReplay.lean','python check_grounding.py'],
    'checks':{'source_elaboration':'passed','independent_process_import_and_axioms':'passed','replay_of_compiled_declarations_against_imports':'passed','entrywise_and_signed_witness_comparison':'passed','assignments':16,'entries_compared':512},
    'checker_detail':'The public theorem has the three displayed axioms. For the supplementary declaration replay, the CLI directory search exceeded a 50-second inspection budget, so KernelReplay.lean invokes its same replayFromImports procedure directly on SplitTree. That replay exited zero.',
    'geometry_source_sha256':'4ce6c1345fc113fe8bc5122c0d58452083c4966775ed4e88855807d4e38ea6f5',
    'independent_receipt_sha256':sha(here/'input-receipt.json'),
    'source_and_check_hashes':{name:sha(here/name) for name in sources+logs},
}
(here/'receipt.json').write_text(json.dumps(payload,indent=2)+'\n')
ordered = sorted(sources+logs+['receipt.json'])
(here/'SHA256SUMS').write_text(''.join(f'{sha(here/name)}  {name}\n' for name in ordered))
archive = 'split-tree-lean.tar.gz'
subprocess.run(['tar','--sort=name','--mtime=@0','--owner=0','--group=0','--numeric-owner','-czf',archive,*sorted(ordered+['SHA256SUMS'])],cwd=here,check=True)
(here/'archive.sha256').write_text(f'{sha(here/archive)}  {archive}\n')
