"""Freeze only post-2325 results plus an atomic search state. All copied files are hash bound."""
from pathlib import Path
import hashlib,json,re,shutil
ROOT=Path(__file__).resolve().parent; prior=ROOT/'checkpoint-2325';dest=ROOT/'checkpoint-2352'
dest.mkdir(exist_ok=False)
manifest0=json.loads((prior/'manifest.json').read_text());hash0=manifest0['files']
def sig(data):
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}
def place(rel,data,ignore_same=True):
    if ignore_same and str(rel) in hash0 and sig(data)['sha256']==hash0[str(rel)]['sha256']:return
    p=dest/rel;p.parent.mkdir(exist_ok=True,parents=True);p.write_bytes(data)
def cp(rel):
    data=(ROOT/rel).read_bytes();place(rel,data)
def j(rel,o):place(rel,(json.dumps(o,indent=2)+'\n').encode(),False)
keep=[
 'export_delta.py',
 'multistage/motifs.cpp','multistage/six64.txt','multistage/six64.log','multistage/five.txt','multistage/five.log',
 'multistage/validate.py','multistage/primary.txt','multistage/virtual_endpoint.py',
 'multistage/checked-primary/schemas.json','multistage/checked-primary/additions.lrat','multistage/checked-primary/report.json',
 'multistage/checked-endpoint/additions.lrat','multistage/checked-endpoint/report.json','multistage/checked-wide/report.json',
 'multistage/direct_cover.cpp','multistage/complete_cover.cpp','multistage/tail_scan.py',
 'multistage/cover-all4.log','multistage/cover-all5-d1-4.log','multistage/cover-all5-d5-17.log',
 'multistage/cover-all5-d1-4.txt','multistage/cover-all5-d5-17.txt',
 'hitting/continue_frontier.py','hitting/parallel_frontier.py','hitting/validate.py','hitting/simd/prepare.py','hitting/simd/extended-tests.json','hitting/simd/checked-medium.log',
 'hitting/probing/add_probe.py','hitting/probing/tune.py','hitting/probing/edge_order.py','hitting/probing/adaptive.py','hitting/probing/sampling.py','hitting/probing/sampling.json','hitting/probing/medium-assumptions.txt',
 'hitting/binary/prepare.py','hitting/backjump/backjump.cpp','hitting/backjump/test_jump.py','hitting/backjump/checks.json',
 'hitting/backjump/eight.log','hitting/backjump/seven.log','hitting/backjump/mixed.log','hitting/backjump/subtree.log',
 'hitting/learned/sample_leaves.py','hitting/learned/lift_leaf.py','hitting/learned/learning.json','hitting/learned/held-out.txt','hitting/learned/train.log',
 'hitting/conquer/prepare.py','hitting/conquer/experiments.py','hitting/root-tail/sampled.json','hitting/root-tail/cube-276.txt'
]
for rel in keep:cp(rel)
for pat in ['hitting/simd/*.log','hitting/probing/*-*.log','hitting/binary/*.log','hitting/learned/check-*.log','hitting/conquer/*/status.json']:
 for p in sorted(ROOT.glob(pat)):cp(p.relative_to(ROOT))
state_path=Path('hitting/continue-six/state.json')
raw=(ROOT/state_path).read_bytes();state=json.loads(raw);place(state_path,raw,False)
assert all(f['cube'] in state['pending'] for f in state.get('in_flight',[]))
assert len({tuple(f['cube']) for f in state.get('in_flight',[])})==len(state.get('in_flight',[]))
prior_state=json.loads((prior/state_path).read_text())
assert state['iterations'][:len(prior_state['iterations'])]==prior_state['iterations']
totals={'full_base_nodes':12823552,'committed_continuation_nodes':0,'distinct_complete_subcube_runs':len(state['complete_subcube_runs']),
        'initial_externally_exhausted_siblings':len(state['initial_externally_exhausted']),'later_external_siblings':0,'interrupted_chunks':0,
        'pending_including_in_flight':len(state['pending']),'in_flight_at_snapshot':len(state.get('in_flight',[]))}
for r in state['iterations']:
    rel=state_path.parent/r['log'];dat=(ROOT/rel).read_bytes();place(rel,dat)
    matches=re.findall(rb'^seconds [^\n]+? nodes (\d+)',dat,re.M)
    if matches:totals['committed_continuation_nodes']+=int(matches[-1])
    if r['exit']==0:totals['interrupted_chunks']+=1;totals['later_external_siblings']+=len(r['exhausted_siblings'])
totals['total_observed_nodes_excluding_currently_running_work']=totals['committed_continuation_nodes']+totals['full_base_nodes']
j('status.json',{'target':'Green14.W_3_17.R1.H1.R1.H4','full_H4':'UNKNOWN','full_kernel_certificate':False,
  'search':totals,'in_flight':state.get('in_flight',[]),'claim':'Durable pending list still includes every in-flight cube. Completed regions are external search state; only separately replayed conditional artifacts carry proof evidence.'})
j('bindings.json',{rel:sig((ROOT/rel).read_bytes()) for rel in [
 'multistage/checked-primary/strengthened.cnf','multistage/checked-endpoint/all-symbolic.cnf','hitting/hitting.cpp','hitting/simd/simd.cpp','hitting/simd/hitting-simd',
 'hitting/hitting','hitting/backjump/subtree.lrat','hitting/conquer/cuber.cpp','hitting/binary/binary.cpp',
 'hitting/learned/width8.lrat','hitting/learned/width10.lrat','hitting/learned/width12.lrat','hitting/learned/width15.lrat']})
place('rebuild_strengthening.py',b"""from pathlib import Path
import hashlib
p=Path(__file__).resolve().parent/'multistage'
rows=(p/'checked-primary/strengthened.cnf').read_text().splitlines()[1:]
seen={frozenset(map(int,l.split()[:-1])) for l in rows}
for l in (p/'checked-endpoint/additions.lrat').read_text().splitlines():
    q=list(map(int,l.split()));c=q[1:q.index(0)];key=frozenset(c)
    if key not in seen: seen.add(key);rows.append(' '.join(map(str,c))+' 0')
out=(f'p cnf 278 {len(rows)}\\n'+'\\n'.join(rows)+'\\n').encode()
assert hashlib.sha256(out).hexdigest()=='36c9df77873b8d98fbce588ad0fcd3a121d3d84b4e4817229ba3cea62ba6ea31'
(p/'checked-endpoint/all-symbolic.cnf').write_bytes(out)
""",False)
place('CONTENTS.md',b"""# Incremental H4 checkpoint

Apply this export over checkpoint-2325 at the same relative paths. The earlier manifest binds its separately preserved original solver and original conditional proofs. The exact H4 result remains UNKNOWN. The work that the durable frontier records as completed came from external search. There is no completed kernel certificate for the full formula.

The new files contain two AP-only six-red shapes and the boundary-specialized original-ID RUP additions, their direct validators, the SIMD solver generator, its compiled hash and matched-node tests, the current parallel single-writer controller, and bounded benchmark results. The original DIMACS is regenerated by certificate/encode.py in the preceding base bundle. From the multistage directory, run validate.py primary.txt checked-primary, then virtual_endpoint.py, which reads the prior strategy/motif-templates.json. Run rebuild_strengthening.py at the lookahead root to reproduce the 23,355-clause input. The combined input has 1,699 interior and 54 boundary learned clauses. The small residue exhaustive search produced the four direct five-red boundary rules in the two cover-all5 output files. These are not a formal completeness theorem about all possible proof rules.

For the search program, run hitting/simd/prepare.py, then compile its generated simd.cpp with g++ -std=c++20 -O3 -march=native -DNDEBUG -flto. The archived machine supports AVX-512 VPOPCNTDQ. The generic scalar implementation remains available in the earlier snapshot. To reproduce random small checks, set H4_SOLVER_BIN to the intended binary and run hitting/validate.py. Each completed subprocess log recorded after the previous checkpoint is included. The atomic state and status.json explicitly identify any in-flight cubes. Their transient output files are excluded. On reconstruction those cubes can be re-explored from the unchanged pending entries.

The bounded comparisons include failed-literal probing, binary implication propagation, conflict-directed backjumping, harvesting original RUP clauses from genuine failed leaves, adaptive row ordering, and incremental cube-and-conquer. The 35-blue H4 subcase still has its two replayed certificates in the previous bundle. A different 135-addition RUP for H4 plus its cube is generated/tested by backjump/test_jump.py and its verified random tests are in checks.json. The hash of that optional regenerated trace is in bindings.json. Generated CNFs, executables, sampled leaf dumps, large rejected learned-clause pools and previous unchanged material are deliberately omitted.
""",False)
files={str(p.relative_to(dest)):sig(p.read_bytes()) for p in sorted(dest.rglob('*')) if p.is_file()}
j('manifest.json',{'previous_manifest':sig((prior/'manifest.json').read_bytes()),'target':'Green14.W_3_17.R1.H1.R1.H4','full_H4':'UNKNOWN','files':files})
print(json.dumps({'manifest':sig((dest/'manifest.json').read_bytes()),'file_count_excluding_manifest':len(files),'total_bytes':sum(v['bytes'] for v in files.values())+(dest/'manifest.json').stat().st_size,'status':totals}))
