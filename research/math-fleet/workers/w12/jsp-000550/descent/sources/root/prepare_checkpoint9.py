#!/usr/bin/env python3
"""Freeze reviewed all-length proofs, one Lean lemma, and the global Selmer gap."""
from pathlib import Path
from datetime import datetime, timezone
import base64, gzip, hashlib, io, json, shutil, tarfile
R=Path(__file__).resolve().parents[1]
OLD=R/'checkpoint-8';OUT=R/'checkpoint-9';WORK=R/'checkpoint9-reproduction'
PREFIX='research/math-fleet/workers/w12/jsp-000550/'
PARENT='af7ad262553dbacd200864a3c759cf2ac1c5dfbd'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def dump(p,x):put(p,json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def cp(p,q):q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
groups=['search2/original-gap-audit/ORIGINAL_SHA256SUMS',
        'c/ratio12/ANCHORLESS_SHA256SUMS','c/ratio12/PAIRING_SHA256SUMS',
        'c/ratio12/partner29/POINTED_SHA256SUMS','c/ratio12/PAIR_SHA256SUMS']
selected=set();verified=[]
for name in groups:
    p=R/name;selected.add(p);rows=[]
    for line in p.read_text().splitlines():
        h,rel=line.split(maxsplit=1);f=(p.parent/rel).resolve()
        assert f.is_relative_to(R.resolve()) and sha(f)==h,(name,rel)
        selected.add(f);rows.append(dict(path=str(f.relative_to(R)),sha256=h))
    verified.append(dict(manifest=name,sha256=sha(p),verified_members=rows))
rootnames=['CHECKPOINT_NINE_REVIEW.md','replay_original_packet.py','retry_original_lean.py',
           'replay_coefficient12_anchorless.py','replay_coefficient12_pairing.py',
           'replay_ratio2.py','checkpoint8-publication.json','prepare_checkpoint9.py']
selected.update(R/'root'/n for n in rootnames)
selected.update(R/n for n in ['c/Transport.lean','c/next-ratio/fields.gp'])
for d in ['original-replay','coefficient12-anchorless-replay','coefficient12-pairing-replay']:
    selected.update(p for p in (R/'root'/d).iterdir() if p.is_file())
def rec(path):return json.loads((R/'root'/path).read_text())
for name in ['original-replay/controls.receipt.json','coefficient12-anchorless-replay/receipt.json',
             'coefficient12-pairing-replay/untwisted.receipt.json','coefficient12-pairing-replay/pointed.receipt.json']:
    a=rec(name);assert a['returncode']==0 and a['stderr_empty']
original=R/'search2/original-gap-audit'
producer=json.loads((original/'clean_lean_replay.json').read_text())
assert producer['lean_version']=='4.33.1' and producer['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474'
for r in producer['proofs']:
    assert r['exit_code']==0 and 'sorryAx' not in r['log'] and 'warning:' not in r['log']
    assert '[propext, Classical.choice, Quot.sound]' in r['log']
assert producer['proofs'][1]['sha256']==sha(original/'TwoPrimePowerObstruction.lean')
rootlean=(R/'root/original-replay/lean.receipt.json').exists()
if rootlean:
    a=rec('original-replay/lean.receipt.json');assert a['returncode']==0 and a['stderr_empty']
    assert a['source_sha256']['search2/original-gap-audit/ORIGINAL_SHA256SUMS']==sha(original/'ORIGINAL_SHA256SUMS')
for p in (OUT,WORK):
    if p.exists():shutil.rmtree(p)
shutil.copytree(OLD,OUT)
for p in sorted(selected):
    cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
cp(R.parent/'runtime-audit/run_lean.py',OUT/'reproduction/run_lean.py')
cp(original/'TwoPrimePowerObstruction.lean',OUT/'lean/TwoPrimePowerObstruction.lean')
cp(original/'TwoPrimePowerObstruction.lean.receipt.json',OUT/'receipts/TwoPrimePowerObstruction.lean.json')
cp(original/'TwoPrimePowerObstruction.lean.log',OUT/'receipts/TwoPrimePowerObstruction.lean.log')
cp(original/'clean_lean_replay.json',OUT/'receipts/TwoPrimePowerObstruction.clean.json')
dump(OUT/'receipts/TwoPrimePowerObstruction.dependencies.json',
     dict(source_sha256=sha(original/'TwoPrimePowerObstruction.lean'),
          local_imports={'Transport.lean':sha(R/'c/Transport.lean')},
          runner_sha256=sha(R.parent/'runtime-audit/run_lean.py'),root_clean_replay=rootlean))
dump(OUT/'descent/ORIGINAL_PAIRING_VERIFIED_MANIFESTS.json',verified)
put(OUT/'descent/CHECKPOINT_NINE_REVIEW.md',(R/'root/CHECKPOINT_NINE_REVIEW.md').read_text())
put(OUT/'all-length/CHECKPOINT_NINE.md','''# New restrictions for all interval lengths

The original conjecture remains open. Under one-way divisibility of the later
interval LCM by the earlier one, every fixed eta>0 gives k<m^(11/24+eta)
for sufficiently large later start m. The number of exceptional later starts
up to T is O(T/(log T)^(1/100)). These are written mathematical arguments using
published analytic estimates, not end-to-end Lean proofs.

* [Owner-count proof](../descent/sources/search2/original-gap-audit/OWNER_COUNT.md)
* [Exceptional-start count](../descent/sources/search2/original-gap-audit/EXCEPTIONAL_STARTS.md)
* [Original scope and remaining gap](../descent/sources/search2/original-gap-audit/ORIGINAL_SCOPE.md)
* [Primary inputs](../descent/sources/search2/original-gap-audit/PRIMARY_INPUTS.md)
* [Exact Lean determinant obstruction](../lean/TwoPrimePowerObstruction.lean)
* [Primary review](../descent/CHECKPOINT_NINE_REVIEW.md)

Sparse shorter intervals remain unresolved. No uniform reduction to length five
has been proved. No effective height threshold or priority claim is asserted.
''')
members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p))
         for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/ORIGINAL_PAIRING_MANIFEST.json',members)
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tf:
    for row in members:
        b=(WORK/row['path']).read_bytes();info=tarfile.TarInfo(row['path']);info.size=len(b);info.mode=0o644;info.mtime=0
        tf.addfile(info,io.BytesIO(b))
arc=OUT/'reproduction/original-and-pairing-sources.tar.gz';arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))
status=json.loads((OUT/'status.json').read_text())
status.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat())
assert len(status['kernel_checked_research_files'])==27
status['kernel_checked_research_files'].append('lean/TwoPrimePowerObstruction.lean')
status['all_length_new_restrictions']=dict(
    premise='M(m,k) divides M(n,k), k>0, n+k<=m',
    length_bound='For every eta>0 and sufficiently large m, k<m^(11/24+eta)',
    exceptional_later_starts='E(T)=O(T/(log T)^(1/100))',
    uniform_in_earlier_start_and_length=True,effective_height_threshold=None,
    asymptotic_proofs_lean_checked=False,determinant_obstruction_kernel_checked=True,
    determinant_root_clean_replay=rootlean,priority_claimed=False,
    proof='all-length/CHECKPOINT_NINE.md')
mask=status['ratio_twelve_reduction']['mask117']
mask.update(everywhere_locally_soluble=True,nonzero_Selmer_class=True,
    global_Kummer_membership=None,known_candidate_Kummer_span_dimension=5,
    known_span_intersection_with_target_Selmer_dimension=1,
    tested_quaternion_classes=4,nonzero_reciprocity_obstruction_found=False,
    proof='descent/sources/c/ratio12/ANCHORLESS_SELMER.md',
    partner_tests='descent/sources/c/ratio12/partner29/POINTED_PARTNER.md')
status['remaining_gap']='The original all-length conjecture is open. The length bound and density-zero exceptional-start result allow shorter sparse exceptions. Length-five coefficient cases 4/3 and 3 are complete in mathematical/CAS scope; cases 3/2,2,4,6,12 remain open. The coefficient12 class117 quartic is everywhere locally soluble; global Kummer membership is unknown. The new coefficient2 twist4 candidate is being independently reviewed and is not certified by this checkpoint.'
status['active_research_subtasks']=['coefficient2 twist4 candidate independent review and complementary twist','original all-length product correlations','coefficient12 global Selmer partner']
status['original_pairing_reproduction_archive']=dict(file='reproduction/original-and-pairing-sources.tar.gz',sha256=sha(arc),manifest='reproduction/ORIGINAL_PAIRING_MANIFEST.json',members=len(members))
assert not status['original_problem_solved'] and not status['complete_lean_solution']
assert status['justin_submission'] is None and status['upstream_merge'] is None
dump(OUT/'status.json',status)
readme=(OUT/'README.md').read_text();start=readme.index('## Current proof obligations');end=readme.index('## Checked results retained')
readme=readme[:start]+'''## Current proof obligations

The [checkpoint-nine review](descent/CHECKPOINT_NINE_REVIEW.md) records two
new restrictions valid at all lengths: k<m^(11/24+eta) for every fixed eta>0
and sufficiently large later start m, and E(T)=O(T/(log T)^(1/100)) for the
number of exceptional later starts. These written proofs use published
analytic estimates. Their exact two-prime-power determinant lemma is the
28th kernel-checked Lean research source. Neither bound excludes all cases.

For coefficient twelve, the class-117 quartic is everywhere locally soluble.
The five constructed candidate Kummer classes yield no independent partner
in its Selmer group, and the four tested quaternion classes give no obstruction.
Global solubility is unresolved. Exact outputs and independent root replays
are saved in the descent packet.

The coefficient-two twist-four candidate is undergoing independent review.
It is not certified in this checkpoint. The coefficient-two complementary
twist and the other remaining ratios are open. The complete coefficient
4/3 and 3 proofs remain unchanged. No second original is claimed.

'''+readme[end:];put(OUT/'README.md',readme)
overview=(OUT/'descent/README.md').read_text()
overview=overview.replace('# Jacobian and elliptic descent certificates','# Jacobian and elliptic descent certificates\n\n## Latest checkpoint\n\nRead [checkpoint nine](CHECKPOINT_NINE_REVIEW.md) for all-length asymptotic restrictions,\nthe additional exact Lean obstruction, and the coefficient-twelve global gap.\nThe original remains open. Earlier checkpoints below retain their historical scope.\n',1)
put(OUT/'descent/README.md',overview)
with (OUT/'reproduction/README.md').open('a') as f:f.write('''
## All-length restrictions and coefficient-twelve partner tests

Extract `original-and-pairing-sources.tar.gz` after the earlier six archives.
`ORIGINAL_PAIRING_MANIFEST.json` binds every member. The sources are also visible
under `../descent/sources/`. The analytic proofs cite published inputs; they
are not represented as Lean proofs. The exact new determinant lemma is under
`../lean/TwoPrimePowerObstruction.lean`. For its clean-source replay, from the
packet root run:

```sh
python3 descent/sources/search2/original-gap-audit/replay_lean.py \\
  --runner reproduction/run_lean.py --transport lean/Transport.lean
```

This rebuilds Transport before checking the new theorem. The runner respects
the shared runtime lock. An exit 75 is a busy runtime and supplies no proof
verdict. Each coefficient-twelve note gives a complete GP command and expected
stdout. Root receipts record actual independent runs with empty stderr.
The previous checkpoint publication receipt is included as well.
''')
lane='''# w12 — JSP-000550 / Erdős 677

Branch: `research/math-fleet/w12-justin-20261204`.
Claim: https://github.com/tharunekam/math-work/issues/59 .
Operations key: `justin-sun:jsp-000550`; foreground run `w12-justin-20261204`, generation 1.

The original remains open. The length-five coefficient cases 4/3 and 3 are
complete at all heights in mathematical/CAS scope. Five coefficient ratios
remain open. There are 28 kernel-checked Lean research sources; there is no
end-to-end Lean proof of the original or the complete coefficient proofs.

Checkpoint nine adds all-length restrictions k<m^(11/24+eta) for fixed eta>0
and sufficiently large m, and E(T)=O(T/(log T)^(1/100)) for later starts.
These are written proofs using published inputs. It also certifies that
coefficient12 class117 is everywhere locally soluble, and records the
exhausted five-dimensional candidate Kummer span and four quaternion tests.
See `jsp-000550/descent/CHECKPOINT_NINE_REVIEW.md` for scope and replay map.

The coefficient2 twist4 candidate is under separate independent review.
One worker develops the all-length product correlation argument; another
reviews that candidate; the primary agent reviews and publishes. Internal
assignments are disjoint. No second original is claimed. No complete Justin
submission, acceptance, award or upstream solution merge is claimed.
Hourly continuation defers to a live owner.
'''
put(R/'checkpoint9-LANE.md',lane)
put(R/'checkpoint9-index.md','''# JSP-000550 / Erdős 677

The w12 lane works on `research/math-fleet/w12-justin-20261204`.
Its packet is `research/math-fleet/workers/w12/jsp-000550/README.md`.
The original remains open. Complete length-five coefficient cases: 4/3 and3.
Checkpoint nine adds all-length asymptotic bounds, an exact Lean determinant
obstruction, and the coefficient12 locally soluble torsor and global gap.
Claim https://github.com/tharunekam/math-work/issues/59 and operations key
`justin-sun:jsp-000550` identify this lane. No complete Justin submission,
acceptance, prize or upstream solution merge is recorded.
'''.replace('and3','and 3'))
files=[p for p in sorted(OUT.rglob('*')) if p.is_file() and p.name!='MANIFEST.json']
dump(OUT/'MANIFEST.json',[dict(path=str(p.relative_to(OUT)),sha256=sha(p),bytes=p.stat().st_size) for p in files])
entries=[]
def entry(p,target):
    b=p.read_bytes();binary=p.suffix=='.gz'
    if not binary:assert not any(c<32 and c not in (9,10,13) for c in b),str(p)
    entries.append(dict(path=target,mode='100644',type='blob',expected_git_blob_sha=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),encoding='base64' if binary else 'utf-8',content=base64.b64encode(b).decode() if binary else p.read_text()))
for p in sorted(OUT.rglob('*')):
    if p.is_file() and (not (OLD/p.relative_to(OUT)).exists() or p.read_bytes()!=(OLD/p.relative_to(OUT)).read_bytes()):entry(p,PREFIX+str(p.relative_to(OUT)))
entry(R/'checkpoint9-LANE.md','research/math-fleet/workers/w12/LANE.md')
entry(R/'checkpoint9-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint9-entries.json';put(target,json.dumps(entries,ensure_ascii=False))
print(json.dumps(dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,
    entries_chars=len(target.read_text()),entries_sha256=sha(target),kernel_checked_sources=28,
    root_clean_lean_replay=rootlean,complete_coefficient_cases=['4/3','3'],original_solved=False),indent=2))
