"""Freeze completed proof artifacts and one atomically replaced search state."""
from pathlib import Path
import json,hashlib,shutil,re
ROOT=Path(__file__).resolve().parent
DEST=ROOT/'checkpoint-2325'
DEST.mkdir(exist_ok=False)
def cp(rel, dest=None):
    dst=DEST/(dest or rel)
    dst.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(ROOT/rel,dst)
for rel in [
    'README.md','tawSolver.cpp','version.txt','simplify_units.py','simplified.json','instrument.py','frontier_summary.py',
    'replay_cube.py','small_tree.py','check_subtree.py','official-h4-60.log','frontier-120.log','frontier.json','sample-cubes.txt',
    'subtree/lifted.lrat','subtree/replay.json','subtree/tree-original-variables.json','subtree/verified.json','subtree/tree-log.txt','subtree/solver.log',
    'affine/whole-taw.log','affine/input-map.json','hitting/README.md','hitting/hitting.cpp','hitting/original-60.cpp','hitting/validate.py',
    'hitting/continue_frontier.py','hitting/make_tree.py','hitting/verify_hitting_tree.py','hitting/drop_anchors.py',
    'hitting/whole.log','hitting/brute-tests.json','hitting/extended-tests.json','hitting/base-last-path.txt',
    'hitting/base-frontier/last-frontier.json','hitting/base-frontier/reconstruction.log','hitting/motif6-audit.json',
    'hitting/comparison/assumptions.txt','hitting/comparison/h4.log','hitting/comparison/motif6.log','hitting/comparison/motif7.log',
    'hitting/comparison/eight/assumptions.txt','hitting/comparison/eight/h4.log','hitting/comparison/eight/motif6.log','hitting/comparison/eight/motif7.log',
    'hitting/eight-proof/hitting-certificate.bin','hitting/eight-proof/hitting-verified.json','hitting/eight-proof/hitting.log','hitting/eight-proof/decision.log',
    'hitting/eight-proof/ap-only/translated/hitting-certificate.bin','hitting/eight-proof/ap-only/translated/hitting-verified.json',
    'hitting/eight-proof/ap-only/translated/affine.json','hitting/eight-proof/ap-only/translated/generation.log',
    'hitting/continue-six/state.json','checkpoint_export.py'
]:cp(rel)
for p in sorted((ROOT/'hitting/eight-proof/ap-only').glob('*.log')):
    cp(p.relative_to(ROOT))
state=json.loads((DEST/'hitting/continue-six/state.json').read_text())
stats={'full_base_nodes':12823552,'initial_externally_exhausted_siblings':len(state['initial_externally_exhausted']),
       'completed_subcube_runs':len(state['complete_subcube_runs']),'interrupted_subcube_runs':0,'continuation_nodes':0,
       'externally_exhausted_siblings_in_interrupted_runs':0,'pending_satisfying_cubes':len(state['pending']),'kernel_checked_full_H4':False}
for row in state['iterations']:
    log='hitting/continue-six/'+row['log'];cp(log)
    txt=(DEST/log).read_text()
    lines=re.findall(r'^seconds [^\n]+ nodes (\d+)',txt,flags=re.M)
    if lines:stats['continuation_nodes']+=int(lines[-1])
    if row['exit']==0:
        stats['interrupted_subcube_runs']+=1
        stats['externally_exhausted_siblings_in_interrupted_runs']+=len(row['exhausted_siblings'])
stats['observed_base_and_continuation_nodes']=stats['full_base_nodes']+stats['continuation_nodes']
stats['certified_partial_consequences']=[
 '35-positive-literal original-CNF clause, both RUP and independent binary tree',
 '8-negative-literal original-CNF clause, independent positive-edge tree',
 'same 8-negative-literal clause using only AP families in [20,275], allowing 46 translated/reflected occurrences']
(DEST/'status.json').write_text(json.dumps(stats,indent=2)+'\n')
(DEST/'reproduce.py').write_text("""from pathlib import Path
import subprocess,sys
root=Path(__file__).resolve().parent
# argv[1] is the frozen certificate/h4.cnf from the base encoding checkpoint.
original=Path(sys.argv[1]).resolve()
import hashlib
assert hashlib.sha256(original.read_bytes()).hexdigest()=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
rows=original.read_text().splitlines()[1:21461]
rows=[l for l in rows if all(20<=abs(int(x))-1<=275 for x in l.split()[:-1])]
derived=root/'hitting/eight-proof/ap-only/interval-20-275.cnf'
derived.write_text(f'p cnf 278 {len(rows)}\\n'+'\\n'.join(rows)+'\\n')
check=root/'hitting/verify_hitting_tree.py'
ass=root/'hitting/comparison/eight/assumptions.txt'
for path,formula in [('hitting/eight-proof',original),('hitting/eight-proof/ap-only/translated',derived)]:
    subprocess.run([sys.executable,str(check),str(root/path),str(formula),str(ass)],check=True)
""")
(DEST/'CONTENTS.md').write_text("""# Frozen H4 search checkpoint

The exact target remains open. See status.json for the completed-search node counts and the outstanding cube count as of this snapshot. Frontier records identify externally exhausted regions. Only the explicitly listed conditional certificates contain independently replayed evidence. The frontier does not constitute a full certificate. Ongoing work continues outside this directory.

The pinned external solver source is provided under its MIT license. The source and fixed input hashes are recorded in manifest.json. Generated CNF instances and compiled executables are omitted. The original H4 DIMACS is regenerated with certificate/encode.py from the preceding checkpoint. The independently strengthened six-motif DIMACS is regenerated with strategy/motif_cnf.py and its supporting frozen template files. The eight-red strict-subinterval instance uses the arithmetic filter in reproduce.py. Run reproduce.py with the path to the original DIMACS to independently replay the two binary positive-clause proofs.

The 35-blue lifted RUP and DPLL certificates use check_subtree.py against the original formula. The script expects the base certificate directory as a sibling to the installed lookahead directory. The pinned tawSolver source builds with g++ -std=c++11 -O3 -DNDEBUG. Its observational patch is instrument.py. The hitting solver builds with g++ -std=c++20 -O3 -mpopcnt -DNDEBUG. Its baseline 60-second measurements were made before adding the assertion on a completed SAT model. This assertion is inactive throughout the recorded UNKNOWN run. The full 8-red H4 cert uses the unstrengthened original.

Every .bin in this export is data for a conditional certificate. manifest.json records SHA-256 as well as the Git blob ID for every included file other than itself.
""")
files={}
for f in sorted(DEST.rglob('*')):
    if not f.is_file():continue
    b=f.read_bytes();files[str(f.relative_to(DEST))]={'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
m={'target':'Green14.W_3_17.R1.H1.R1.H4','result':'UNKNOWN','source_commit':'237cbfc4d9b772a29e125928959af14cb4495d3e',
   'inputs':{'base_h4':'0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729','six_motif':hashlib.sha256((ROOT.parent/'strategy/motif6.cnf').read_bytes()).hexdigest(),'guarded_affine':'19cd36453101cb4bbbb9f8395e71acf4a200cb36066034e1b6730cd933c99234'},
   'files':files}
manifest=DEST/'manifest.json';manifest.write_text(json.dumps(m,indent=2)+'\n')
b=manifest.read_bytes()
print(json.dumps({'path':str(DEST),'files_excluding_manifest':len(files),'bytes':sum(x['bytes'] for x in files.values())+len(b),
    'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'status':stats}))
