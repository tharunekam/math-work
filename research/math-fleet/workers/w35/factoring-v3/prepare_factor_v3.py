#!/usr/bin/env python3
"""Prepare disjoint bounded shards from the reviewed v2 factoring runner."""
from pathlib import Path
import hashlib, json, shutil

base = Path(__file__).resolve().parent
old = base / 'factor_v2'
new = base / 'factor_v3'
new.mkdir(exist_ok=True)
newid = 'w35-erdos1052-h1-ecm-1m-sigma4000000-v3'
source = (old/'run.py').read_text()
changes = [
    ('"sigma_start":2000000,', '"sigma_start":4000000, "lanes":8,'),
    ('"curves":16,', '"curves":8,'),
    ('"total_budget_seconds":3000,', '"total_budget_seconds":1800,'),
    ('planned=list(range(settings["sigma_start"],settings["sigma_start"]+settings["curves"]))', 'assert args.lane in range(settings["lanes"])\n    sigma_start=settings["sigma_start"]+100*args.lane\n    planned=list(range(sigma_start,sigma_start+settings["curves"]))'),
    ('"entry_id":args.entry,"target_id":manifest["target_id"],', '"entry_id":args.entry,"lane":args.lane,"target_id":manifest["target_id"],'),
    ('parser.add_argument("--entry",choices=sorted(ALLOWED_IDS))', 'parser.add_argument("--entry",choices=sorted(ALLOWED_IDS))\n    parser.add_argument("--lane",type=int,choices=range(8))'),
    ('w35-erdos1052-h1-ecm-1m-sigma2000000-v2', newid),
    ('if not all((args.entry,args.output,args.build_root)):', 'if not all((args.entry,args.output,args.build_root)) or args.lane is None:'),
    ('--entry, --output and --build-root are required for a run', '--entry, --lane, --output and --build-root are required for a run'),
]
for before, after in changes:
    assert source.count(before)==1, before
    source=source.replace(before,after)
(new/'run.py').write_text(source)
manifest=json.loads((old/'manifest.json').read_text())
manifest['batch_id']=newid
manifest['settings'].update(sigma_start=4000000,lanes=8,curves=8,total_budget_seconds=1800)
manifest['previous_packet']={
    'batch_id':json.loads((old/'manifest.json').read_text())['batch_id'],
    'manifest_sha256':hashlib.sha256((old/'manifest.json').read_bytes()).hexdigest(),
    'runner_sha256':hashlib.sha256((old/'run.py').read_bytes()).hexdigest(),
    'evidence_commit':'90d58bc3ef7540a09f92e156ee65b643ea765000',
    'run_id':47415664410,
}
manifest['lane_sigma_ranges']=[{'lane':i,'first':4000000+100*i,'last':4000007+100*i}for i in range(8)]
(new/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
shutil.copytree(old/'inputs',new/'inputs',dirs_exist_ok=True)
for q in [7321,9497]:
    workflow=(old/'workflow.yml').read_text()
    workflow=workflow.replace('W35 bounded ECM second factor batch',f'W35 q{q} bounded ECM third batch')
    workflow=workflow.replace('math-fleet-w35-factor-v2.yml',f'math-fleet-w35-factor-v3-q{q}.yml')
    workflow=workflow.replace('factoring-v2','factoring-v3')
    workflow=workflow.replace('group: math-fleet-w35-ecm-v2',f'group: math-fleet-w35-ecm-v3-q{q}')
    workflow=workflow.replace('timeout-minutes: 60','timeout-minutes: 45')
    workflow=workflow.replace('case: [q7321-L, q7321-M, q9497-L, q9497-M]',f'case: [q{q}-L, q{q}-M]\n        lane: [0, 1, 2, 3, 4, 5, 6, 7]')
    workflow=workflow.replace("--entry '${{ matrix.case }}' \\\n", "--entry '${{ matrix.case }}' \\\n            --lane '${{ matrix.lane }}' \\\n")
    workflow=workflow.replace('w35-ecm-v2-${{ matrix.case }}','w35-ecm-v3-${{ matrix.case }}-lane${{ matrix.lane }}')
    (new/f'workflow-q{q}.yml').write_text(workflow)
(new/'README.md').write_text('''# W35 third bounded factor batch

This packet extends exact factor discovery for the two remaining H1 cases,
7321 and9497. It keeps the reviewed v2 factor verification, residue handling,
input validation, source pin and build positive control unchanged. Only the
disjoint sigma shards and bounded execution dimensions change.

Each cofactor has eight lanes of eight curves. Lane i uses sigma
4000000+100*i through4000007+100*i. None overlaps the hosted1m/2m blocks,
the local q7321 blocks around1000–4400, the local q9497 blocks around9.5m,
or the q7321-L representation benchmark at sigma3000000.

B1=1000000 and B2=100000000; each curve is limited to300seconds and128MB
stage2 memory. Each job has a1800second total runner-script budget including
build. Four jobs per q run concurrently. Separate workflows let a completed
q search be cancelled without cancelling work on the other remaining q.
Every job stops after an independently verified proper factor and uploads
full inputs, raw logs, command receipts, saved residues, digests, and explicit
attempted/completed/remaining sigma lists. Timeout and budget exhaustion
remain incomplete computation, never negative mathematical results.

No Lean theorem or target completion is claimed by this packet. A useful
factor must next be checked in Lean against the exact target hypothesis.
''')
print(json.dumps({p.name:hashlib.sha256(p.read_bytes()).hexdigest()for p in sorted(new.iterdir())if p.is_file()}))
