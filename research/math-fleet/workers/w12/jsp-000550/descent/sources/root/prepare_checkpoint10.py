#!/usr/bin/env python3
"""Snapshot the independently reproduced coefficient-two rootclass4 exclusion."""
from pathlib import Path
from datetime import datetime, timezone
import base64, gzip, hashlib, io, json, shutil, tarfile
R=Path(__file__).resolve().parents[1]
OLD=R/'checkpoint-9';OUT=R/'checkpoint-10';WORK=R/'checkpoint10-reproduction'
PREFIX='research/math-fleet/workers/w12/jsp-000550/'
PARENT='7c4cba770c574bb5dac1fc674fbd71bde879f5a3'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def dump(p,x):put(p,json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def cp(p,q):q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
groups=['general/ratio2/twist4-certificate/MANIFEST.sha256',
        'general/ratio2/twist4-certificate/DEPENDENCIES.sha256',
        'c/ratio2-twist4-review/REVIEW_SHA256SUMS']
selected=set();verified=[]
for name in groups:
    p=R/name;selected.add(p);rows=[]
    for line in p.read_text().splitlines():
        h,rel=line.split(maxsplit=1);f=(p.parent/rel).resolve()
        assert f.is_relative_to(R.resolve()) and sha(f)==h,(name,rel)
        selected.add(f);rows.append(dict(path=str(f.relative_to(R)),sha256=h))
    verified.append(dict(manifest=name,sha256=sha(p),verified_members=rows))
selected.add(R/'general/ratio2/RATIO_TWO.md')
for name in ['CHECKPOINT_TEN_REVIEW.md','replay_twist4.py','replay_twist4_independent.py',
             'replay_ratio2.py','checkpoint9-publication.json','prepare_checkpoint10.py']:
    selected.add(R/'root'/name)
for d in ['twist4-replay','twist4-independent-replay']:
    selected.update(p for p in (R/'root'/d).iterdir() if p.is_file())
replays=[]
for d,g in [('twist4-replay',groups[0]),('twist4-independent-replay',groups[2])]:
    a=json.loads((R/'root'/d/'receipt.json').read_text())
    assert a['returncode']==0 and a['stderr_empty'] and a['source_sha256'][g]==sha(R/g)
    replays.append(a)
for p in (OUT,WORK):
    if p.exists():shutil.rmtree(p)
shutil.copytree(OLD,OUT)
for p in sorted(selected):
    cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
dump(OUT/'descent/TWIST4_VERIFIED_MANIFESTS.json',verified)
put(OUT/'descent/CHECKPOINT_TEN_REVIEW.md',(R/'root/CHECKPOINT_TEN_REVIEW.md').read_text())
put(OUT/'ratio-two/TWIST4_EXCLUSION.md','''# Complete root-class-four exclusion for coefficient two

Let F(c)=c(c²−1)(c²−4). A positive length-five equal-LCM pair with
F(y)=2F(x) cannot have sextic root class 4 in the established ordering.
This is an all-height mathematical/CAS exclusion. Root class 7, which
contains the overlapping centers (7,8), remains unresolved. The full
coefficient-two case and the original arbitrary-length problem are open.

The global rank-four Jacobian supplies a complete coefficient quotient
modulo 24. Compatible halves in all 15 quartic curves share the same six
root-field signs. Exhaustive dyadic squareclass and logarithm calculations
leave two matching masks; eight complete finite Jacobian reductions leave
neither. The independent implementation regenerates all signed disks,
local root squares, logarithms, flags, group orders and finite intersections.

* [Full proof](../descent/sources/general/ratio2/twist4-certificate/TWIST4_EXCLUSION.md)
* [Rank argument](../descent/sources/general/ratio2/twist4-certificate/JACOBIAN_RANK.md)
* [Independent review](../descent/sources/c/ratio2-twist4-review/INDEPENDENT_REVIEW.md)
* [Primary replay receipt](../descent/sources/root/twist4-replay/receipt.json)
* [Independent replay receipt](../descent/sources/root/twist4-independent-replay/receipt.json)
* [Checkpoint review](../descent/CHECKPOINT_TEN_REVIEW.md)

The primary agent ran both source-only replays, with exit zero, empty stderr
and exact frozen output matches. No global rank bound for a degree-fifteen
elliptic curve, finite height cutoff, or unexecuted external script is used
in this exclusion. The proof is not end-to-end Lean formalized.
''')
members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p))
         for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/TWIST4_MANIFEST.json',members)
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tf:
    for row in members:
        b=(WORK/row['path']).read_bytes();info=tarfile.TarInfo(row['path']);info.size=len(b);info.mode=0o644;info.mtime=0
        tf.addfile(info,io.BytesIO(b))
arc=OUT/'reproduction/twist4-sources.tar.gz';arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))
status=json.loads((OUT/'status.json').read_text())
status.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat())
r2=status['ratio_two_reduction'];r2['remaining_twists']=[7]
r2['required_global_rank_upper_bounds']={'7':5}
r2['remaining_obligation']='Rootclass4 is excluded independently of the degree15 elliptic rank. Class7 remains: classify all relevant rational directions on its surviving covers, or prove the remaining degree15 elliptic rank is at most5 and apply the existing complete known-subgroup classification.'
r2['rootclass4_exclusion']=dict(solved=True,height_restriction=None,rational_jacobian_rank=4,
    global_coefficient_modulus=24,signed_dyadic_disks=128,matching_masks_after_dyadic=[10018860,11043092],
    initial_tuples_per_mask=5184,good_primes=[17,53,59,61,127,367,823,853],
    stage_survivors=[[1728,1728],[576,576],[192,192],[96,96],[16,32],[8,32],[0,8],[0,0]],
    final_intersections=0,degree15_elliptic_rank_required=False,independent_implementation=True,
    actual_root_replays=[dict(seconds=a['seconds'],returncode=a['returncode'],stderr_empty=a['stderr_empty'],byte_identical_to=a['byte_identical_to']) for a in replays],
    end_to_end_lean_checked=False,proof='ratio-two/TWIST4_EXCLUSION.md')
status['remaining_gap']='The original all-length conjecture is open. Length-five coefficients 4/3 and3 are complete; coefficient2 rootclass4 is excluded at every height but rootclass7 remains open. Five full coefficient cases 3/2,2,4,6,12 remain. All-length asymptotic bounds allow sparse shorter exceptions. Coefficient12 class117 has unknown global Kummer membership.'
status['remaining_gap']=status['remaining_gap'].replace('and3','and 3')
status['active_research_subtasks']=['coefficient2 rootclass7 global classification','coefficient6 signed local/global reduction','original all-length product correlations']
status['twist4_reproduction_archive']=dict(file='reproduction/twist4-sources.tar.gz',sha256=sha(arc),manifest='reproduction/TWIST4_MANIFEST.json',members=len(members))
assert len(status['kernel_checked_research_files'])==28 and len(status['complete_coefficient_cases'])==2
assert not status['original_problem_solved'] and not status['complete_lean_solution'] and not r2['ratio_solved']
assert status['justin_submission'] is None and status['upstream_merge'] is None
dump(OUT/'status.json',status)
readme=(OUT/'README.md').read_text();start=readme.index('## Current proof obligations');end=readme.index('## Checked results retained')
readme=readme[:start]+'''## Current proof obligations

The [checkpoint-ten review](descent/CHECKPOINT_TEN_REVIEW.md) establishes the
complete all-height exclusion of coefficient-two root class 4. Its normalized
half coordinates, exhaustive dyadic calculations and eight finite-prime
Jacobians have a separate mathematical review and independently implemented
full replay. [Complete root-class proof](ratio-two/TWIST4_EXCLUSION.md).

Root class 7 remains open for coefficient two, including the known overlapping
centers (7,8). The coefficient-two result is therefore still incomplete.
The complete length-five coefficient cases 4/3 and 3 and all 28 kernel-checked
Lean research sources remain unchanged. These coefficient proofs are not
end-to-end Lean formalizations.

The [checkpoint-nine all-length restrictions](all-length/CHECKPOINT_NINE.md)
give k<m^(11/24+eta) for fixed eta>0 and sufficiently large m, and
E(T)=O(T/(log T)^(1/100)). They allow shorter sparse exceptions. Coefficient12
class117 is everywhere locally soluble with unknown global Kummer membership.
No complete original solution or prize submission is claimed.

'''+readme[end:];put(OUT/'README.md',readme)
overview=(OUT/'descent/README.md').read_text()
overview=overview.replace('# Jacobian and elliptic descent certificates','# Jacobian and elliptic descent certificates\n\n## Latest completed subcase\n\n[Checkpoint ten](CHECKPOINT_TEN_REVIEW.md) excludes coefficient-two root class4\nat all heights. Root class7 and the full original remain open. Earlier\ncheckpoint headings below retain their historical scope.\n',1)
put(OUT/'descent/README.md',overview)
with (OUT/'ratio-two/README.md').open('a') as f:f.write('''
## Complete exclusion of root class four

[Checkpoint ten](TWIST4_EXCLUSION.md) excludes class4 at every height,
using the rational Jacobian and compatible half coordinates. This removes
the need for a degree15 elliptic rank bound on that class. Class7 remains
open. The previous arithmetic and subgroup results above are retained.
''')
with (OUT/'reproduction/README.md').open('a') as f:f.write('''
## Coefficient-two root class four

Extract `twist4-sources.tar.gz` after the earlier seven archives.
`TWIST4_MANIFEST.json` lists every entry. From the extracted source root,
run each replay with PARI/GP 2.17.2 and Python with NumPy:

```sh
python3 general/ratio2/twist4-certificate/replay.py --gp /path/to/gp
python3 c/ratio2-twist4-review/replay.py --gp /path/to/gp
```

Compare the first output to `general/ratio2/twist4-certificate/receipt.json`
and the second to `c/ratio2-twist4-review/verification.txt`. Both must exit
zero with empty stderr. The second replay regenerates its arithmetic files
and checks those as well. Root receipts record both actual complete runs.
The rootclass4 result is mathematical/CAS, not end-to-end Lean. It does not
exclude rootclass7 or settle the full coefficient-two case.
''')
lane='''# w12 — JSP-000550 / Erdős 677

Branch: `research/math-fleet/w12-justin-20261204`.
Claim: https://github.com/tharunekam/math-work/issues/59 .
Operations key: `justin-sun:jsp-000550`; foreground run `w12-justin-20261204`, generation 1.

The original remains open. Length-five coefficients 4/3 and 3 are complete
in mathematical/CAS scope. Checkpoint ten additionally excludes coefficient2
rootclass4 at every height; rootclass7 and full coefficient2 remain open.
The exact proof and independent replays are in
`jsp-000550/ratio-two/TWIST4_EXCLUSION.md` and the checkpoint-ten review.
There are 28 kernel-checked Lean research sources. The complete coefficient
and rootclass proofs are not end-to-end Lean formalized.

Checkpoint nine's all-length bounds and coefficient12 global-gap certificates
remain preserved. Five full coefficient ratios and arbitrary lengths are open.

The general arithmetic worker owns coefficient2 rootclass7. The coefficient
worker owns coefficient6, preserving overlap(3,4). The other worker develops
all-length product correlations. The primary reviews, replays and publishes.
No second original is claimed. No complete Justin submission, acceptance,
award or upstream solution merge is claimed. Continuation defers to a live owner.
'''
put(R/'checkpoint10-LANE.md',lane)
put(R/'checkpoint10-index.md','''# JSP-000550 / Erdős 677

The w12 lane works on `research/math-fleet/w12-justin-20261204`.
Its packet is `research/math-fleet/workers/w12/jsp-000550/README.md`.
The original remains open. Complete length-five coefficients: 4/3 and 3.
Checkpoint ten excludes coefficient2 rootclass4 at all heights; rootclass7
and the full coefficient remain open. All prior all-length bounds and
coefficient12 global-gap work are preserved.
Claim https://github.com/tharunekam/math-work/issues/59 and operations key
`justin-sun:jsp-000550` identify this lane. No complete Justin submission,
acceptance, prize or upstream solution merge is recorded.
''')
files=[p for p in sorted(OUT.rglob('*')) if p.is_file() and p.name!='MANIFEST.json']
dump(OUT/'MANIFEST.json',[dict(path=str(p.relative_to(OUT)),sha256=sha(p),bytes=p.stat().st_size) for p in files])
entries=[]
def entry(p,target):
    b=p.read_bytes();binary=p.suffix=='.gz'
    if not binary:assert not any(c<32 and c not in (9,10,13) for c in b),str(p)
    entries.append(dict(path=target,mode='100644',type='blob',expected_git_blob_sha=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),encoding='base64' if binary else 'utf-8',content=base64.b64encode(b).decode() if binary else p.read_text()))
for p in sorted(OUT.rglob('*')):
    if p.is_file() and (not (OLD/p.relative_to(OUT)).exists() or p.read_bytes()!=(OLD/p.relative_to(OUT)).read_bytes()):entry(p,PREFIX+str(p.relative_to(OUT)))
entry(R/'checkpoint10-LANE.md','research/math-fleet/workers/w12/LANE.md')
entry(R/'checkpoint10-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint10-entries.json';put(target,json.dumps(entries,ensure_ascii=False))
print(json.dumps(dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,
    entries_chars=len(target.read_text()),entries_sha256=sha(target),kernel_checked_sources=28,
    complete_coefficient_cases=['4/3','3'],coefficient2_rootclass4_excluded=True,original_solved=False),indent=2))
