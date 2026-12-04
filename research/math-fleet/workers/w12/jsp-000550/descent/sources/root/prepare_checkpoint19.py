#!/usr/bin/env python3
"""Build the research snapshot from completed verifications only."""
from pathlib import Path
from datetime import datetime,timezone
import base64,gzip,hashlib,io,json,shutil,tarfile
R=Path(__file__).resolve().parents[1];OLD=R/'checkpoint-18';OUT=R/'checkpoint-19';WORK=R/'checkpoint19-reproduction'
PARENT='dcbd04bea0375382c150048807c58f9c3e9c6d31';PREFIX='research/math-fleet/workers/w12/jsp-000550/'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def dump(p,v):put(p,json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def cp(p,q):q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
selected=set();base=R/'root';rep=base/'checkpoint19-replay'
receipts=sorted(rep.glob('*.receipt.json'))
for p in receipts:
 v=json.loads(p.read_text());assert v['returncode']==0 and v['stderr_empty'] and not v['original_solved']
 for n,h in v['source_sha256'].items():assert sha(R/n)==h,n;selected.add(R/n)
 assert sha(rep/(v['mode']+'.stdout'))==v['stdout_sha256'] and (rep/(v['mode']+'.stderr')).read_bytes()==b''
selected.update(p for p in rep.iterdir() if p.is_file())

tasks=json.loads((base/'checkpoint19-tasks.json').read_text())
assert {p.name.removesuffix('.receipt.json') for p in receipts}==set(tasks)
for n in ['prepare_checkpoint19.py','replay_checkpoint19.py','checkpoint19-tasks.json','freeze_checkpoint19.py','replay_ratio2.py','checkpoint18-publication.json','checkpoint19-disk-receipt.json','OVERLAP72_REVIEW.md','CHECKPOINT_NINETEEN_REVIEW.md','PRIZE_STATUS.md','lean-core19/verify_binding.py','lean-core19/binding.txt']:selected.add(base/n)
src=base/'lean-core19/Mod72Finite.lean';lg=src.with_suffix('.lean.log');rc=src.with_suffix('.lean.receipt.json')
rr=json.loads(rc.read_text());assert rr['exit_code']==0 and rr['source_sha256_before']==rr['source_sha256_after']==sha(src) and 'sorryAx' not in lg.read_text() and 'error:' not in lg.read_text()
selected.update([src,lg,rc])
for f in selected:assert f.is_file() and f.resolve().is_relative_to(R)
for d in [OUT,WORK]:
 if d.exists():shutil.rmtree(d)
shutil.copytree(OLD,OUT)
for p in sorted(selected):cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
cp(src,OUT/'lean'/src.name);cp(lg,OUT/'receipts'/lg.name);cp(rc,OUT/'receipts/Mod72Finite.lean.json')

for p,fn in [(base/'CHECKPOINT_NINETEEN_REVIEW.md','descent/CHECKPOINT_NINETEEN_REVIEW.md'),(base/'OVERLAP72_REVIEW.md','ratio-two/OVERLAP72_REVIEW.md'),(base/'theta-infinity/THETA_AND_NODE.md','ratio-two/THETA_AND_NODE.md'),(base/'odd-infinity/ODD_INFINITY.md','ratio-two/ODD_INFINITY.md'),(R/'general/ratio2/nonmatching/first-pairing/FIRST_NONMATCHING_PAIRING.md','ratio-two/FIRST_NONMATCHING_PAIRING.md'),(R/'c/ratio6/anchor-pairing/ANCHOR_PAIRING.md','ratio-six/E3_ANCHOR_PAIRING.md')]:cp(p,OUT/fn)
members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/CHECKPOINT_NINETEEN_MANIFEST.json',members);buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tar:
 for row in members:
  data=(WORK/row['path']).read_bytes();t=tarfile.TarInfo(row['path']);t.size=len(data);t.mode=0o644;t.mtime=0;tar.addfile(t,io.BytesIO(data))
arc=OUT/'reproduction/overlap-mod72-and-pairings.tar.gz';arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))

s=json.loads((OLD/'status.json').read_text());s.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat());s['kernel_checked_research_files'].append('lean/Mod72Finite.lean')
s['checkpoint_nineteen']=dict(review='descent/CHECKPOINT_NINETEEN_REVIEW.md',necessary_Jacobian_modulus=72,unique_generator_residue=[2,0,1,70],overlap_exact_generator_coordinates=[2,0,1,-2],common_orientation=1,orientation_resolved_dyadic_disks=32,mod16_by_mod9_start=1296,mod16_by_mod9_survivors=16,distinct_mod72_classes=1,complete_rational_point_set=False,infinity_generator_locally_indivisible_at=[2,509],node509_order=258064,node509_sylow_order=16,selected_509_signed_counts=[19,19],three_power_pole_fiber_transitive_every_level=True,nonmatching_quartics=2,coefficient2_mixed_pairing_8404992=0,E3_b_by_c304=0,arithmetic_replays=sorted(tasks))
s['checkpoint_nineteen_reproduction_archive']=dict(file=str(arc.relative_to(OUT)),sha256=sha(arc),members=len(members),manifest='reproduction/CHECKPOINT_NINETEEN_MANIFEST.json')
s['remaining_gap']='Original conjecture and five length-five ratios remain open. Coefficient two: an actual candidate must differ from the known overlap by an element of 72J(Q); other rational points in that coset remain possible. Coefficient six: pairings do not resolve the full rank or candidate directions. No original-solution PR.'
assert len(s['kernel_checked_research_files'])==34 and not s['original_problem_solved'] and not s['complete_lean_solution'] and s['justin_submission'] is None and s['upstream_merge'] is None
dump(OUT/'status.json',s)
statement='[Checkpoint nineteen](descent/CHECKPOINT_NINETEEN_REVIEW.md) proves that a coefficient-two candidate must lie in the same Jacobian class as the genuine overlap modulo 72, and gives its exact generator coordinate. It also certifies the E3 anchor pairing and the first mixed coefficient-two pairing. There are 34 checked Lean research sources. The original conjecture, five length-five ratios and a global point classification remain open; no original-solution submission or acceptance.'
t=(OUT/'README.md').read_text().replace('retains 33 kernel-checked','retains 34 kernel-checked').replace('The sixteen archives','The seventeen archives')
a=t.index('## Current proof obligations');b=t.index('## Checked results retained');put(OUT/'README.md',t[:a]+'## Current proof obligations\n\n'+statement+'\n\n'+t[b:])
for n,app in [('descent/README.md','[Checkpoint nineteen](CHECKPOINT_NINETEEN_REVIEW.md).'),('reproduction/README.md','The seventeenth archive, '+arc.name+', contains the signed mod-72 computation, local theta fibers, nodal arithmetic, three-power pole calculation and distinct elliptic pairing computations. See CHECKPOINT_NINETEEN_MANIFEST.json.')]:
 with (OUT/n).open('a') as f:f.write('\n## Checkpoint nineteen\n\n'+app+'\n')
for n,title in [('checkpoint19-LANE.md','w12 — JSP-000550'),('checkpoint19-index.md','JSP-000550 / Erdős 677')]:
 put(R/n,'# '+title+'\n\nBranch research/math-fleet/w12-justin-20261204; [claim 59](https://github.com/tharunekam/math-work/issues/59); operations key justin-sun:jsp-000550. Check the live lease before work.\n\n'+statement.replace('(descent/', '(https://github.com/tharunekam/math-work/blob/research/math-fleet/w12-justin-20261204/'+PREFIX+'descent/')+'\n')
files=[p for p in sorted(OUT.rglob('*')) if p.is_file() and p.name!='MANIFEST.json']
dump(OUT/'MANIFEST.json',[dict(path=str(p.relative_to(OUT)),sha256=sha(p),bytes=p.stat().st_size) for p in files])
entries=[]
def entry(p,target):
 b=p.read_bytes();bi=p.suffix=='.gz'
 if not bi:assert not any(c<32 and c not in (9,10,13) for c in b),p
 entries.append(dict(path=target,mode='100644',type='blob',expected_git_blob_sha=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),encoding='base64' if bi else 'utf-8',content=base64.b64encode(b).decode() if bi else p.read_text()))
for p in sorted(OUT.rglob('*')):
 if p.is_file() and (not (OLD/p.relative_to(OUT)).exists() or p.read_bytes()!=(OLD/p.relative_to(OUT)).read_bytes()):entry(p,PREFIX+str(p.relative_to(OUT)))
entry(R/'checkpoint19-LANE.md','research/math-fleet/workers/w12/LANE.md');entry(R/'checkpoint19-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint19-entries.json';put(target,json.dumps(entries,ensure_ascii=False));meta=dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,archive_sha256=sha(arc),entries_chars=len(target.read_text()),entries_sha256=sha(target),replays=len(receipts),original_solved=False)
dump(R/'checkpoint19-entry-meta.json',meta);print(json.dumps(meta,indent=2))
