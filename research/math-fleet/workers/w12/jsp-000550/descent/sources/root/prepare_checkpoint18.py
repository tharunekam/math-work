#!/usr/bin/env python3
"""Build the research snapshot from completed verifications only."""
from pathlib import Path
from datetime import datetime,timezone
import base64,gzip,hashlib,io,json,shutil,tarfile
R=Path(__file__).resolve().parents[1];OLD=R/'checkpoint-17';OUT=R/'checkpoint-18';WORK=R/'checkpoint18-reproduction'
PARENT='23945dc23290e1474b3f4a4eb966afbe51d855b3';PREFIX='research/math-fleet/workers/w12/jsp-000550/'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def dump(p,v):put(p,json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def cp(p,q):q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
selected=set();base=R/'root';rep=base/'checkpoint18-replay'
receipts=sorted(rep.glob('*.receipt.json'))
for p in receipts:
 v=json.loads(p.read_text());assert v['returncode']==0 and v['stderr_empty'] and not v['original_solved']
 for n,h in v['source_sha256'].items():assert sha(R/n)==h,n;selected.add(R/n)
 assert sha(rep/(v['mode']+'.stdout'))==v['stdout_sha256'] and (rep/(v['mode']+'.stderr')).read_bytes()==b''
selected.update(p for p in rep.iterdir() if p.is_file())

tasks=json.loads((base/'checkpoint18-tasks.json').read_text())
assert {p.name.removesuffix('.receipt.json') for p in receipts}==set(tasks)
for n in ['prepare_checkpoint18.py','replay_checkpoint18.py','checkpoint18-tasks.json','freeze_checkpoint18_tasks.py','verify_selmer_execution.py','replay_ratio2.py','checkpoint17-publication.json','checkpoint18-disk-receipt.json','ROOT7_STRICT_DIRECTIONS.md','CHECKPOINT_EIGHTEEN_REVIEW.md','PRIZE_STATUS.md']:selected.add(base/n)
src=R/'c/MeasuredDirections.lean'; lg=src.with_suffix('.lean.log');rc=src.with_suffix('.lean.receipt.json')
for rr in [rc,base/'lean-replay18/MeasuredDirections.lean.receipt.json']:
 v=json.loads(rr.read_text()); assert v['exit_code']==0 and v['source_sha256_before']==v['source_sha256_after']==sha(src)
assert lg.read_bytes()==(base/'lean-replay18/MeasuredDirections.lean.log').read_bytes() and 'sorryAx' not in lg.read_text() and 'error:' not in lg.read_text()
selected.update(p for p in (base/'lean-replay18').iterdir() if p.is_file())
for f in selected:assert f.is_file() and f.resolve().is_relative_to(R)
for d in [OUT,WORK]:
 if d.exists():shutil.rmtree(d)
shutil.copytree(OLD,OUT)
for p in sorted(selected):cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
cp(src,OUT/'lean'/src.name);cp(lg,OUT/'receipts'/lg.name);cp(rc,OUT/'receipts/MeasuredDirections.lean.json')

for p,fn in [(base/'CHECKPOINT_EIGHTEEN_REVIEW.md','descent/CHECKPOINT_EIGHTEEN_REVIEW.md'),(base/'ROOT7_STRICT_DIRECTIONS.md','ratio-two/ROOT7_STRICT_DIRECTIONS.md'),(R/'search2/ratio2-steinberg-arithmetic/selmer-local/SEL2_DIMENSIONS.md','ratio-two/SEL2_DIMENSIONS.md'),(R/'general/ratio2/nonmatching/COMPACT_CLASS.md','ratio-two/COMPACT_NONMATCHING_CLASS.md'),(R/'c/ratio6/ct-conics/type-method/COORDINATE_FREE_PAIRING.md','ratio-six/COORDINATE_FREE_PAIRING.md'),(R/'search2/ratio6-type-review/FISHER_CONTENT_REVIEW.md','ratio-six/FISHER_CONTENT_REVIEW.md'),(R/'general/review6/type-method/REVIEW.md','ratio-six/ORIENTATION_REVIEW.md')]:cp(p,OUT/fn)
members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/CHECKPOINT_EIGHTEEN_MANIFEST.json',members);buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tar:
 for row in members:
  data=(WORK/row['path']).read_bytes();t=tarfile.TarInfo(row['path']);t.size=len(data);t.mode=0o644;t.mtime=0;tar.addfile(t,io.BytesIO(data))
arc=OUT/'reproduction/selmer-directions-and-pairing.tar.gz';arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))

s=json.loads((OLD/'status.json').read_text());s.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat());s['kernel_checked_research_files'].append('lean/MeasuredDirections.lean')
s['checkpoint_eighteen']=dict(review='descent/CHECKPOINT_EIGHTEEN_REVIEW.md',both_twist_two_Selmer_dimensions='8+c',c_known=False,matching_dimensions=[5,7],mixed_complement_dimensions=[3,1],explicit_localization_rank=19,matching_plus_unit_columns=43,elliptic_constraint_rank=35,finite_K_completions=19,finite_M_completions=44,real_K_completions=3,unrestricted_measured_classes=256,measured_sieve_survivors=[0,80],original_matching_masks=[0,3654144],sufficient_good_primes=[17,53,59],strict_component_zero_at_test_primes=34,local_sieve_is_independent_recovery=True,nonmatching_K36_rep_height=211,nonmatching_M45_rep_max_digits=43,E43_pairing_c304_h40=0,E43_pairing_multiplicative=1,E43_restricted_four_space_pairing_rank=0,full_elliptic_Mordell_Weil_rank_known=False,arithmetic_replays=sorted(tasks))
s['checkpoint_eighteen_reproduction_archive']=dict(file=str(arc.relative_to(OUT)),sha256=sha(arc),members=len(members),manifest='reproduction/CHECKPOINT_EIGHTEEN_MANIFEST.json')
s['remaining_gap']='Original conjecture and five length-five ratios remain open. Coefficient two: both unrestricted elliptic Selmer dimensions are 8+c with c unknown; no exhaustive global point classification. Coefficient six: one global E43 pairing proven zero, not a rank or rational-direction exclusion. No original-solution PR.'
assert len(s['kernel_checked_research_files'])==33 and not s['original_problem_solved'] and not s['complete_lean_solution'] and s['justin_submission'] is None and s['upstream_merge'] is None
dump(OUT/'status.json',s)
statement='[Checkpoint eighteen](descent/CHECKPOINT_EIGHTEEN_REVIEW.md) gives both coefficient-two unrestricted two-Selmer dimensions exactly as 8+c, with c still unknown; it independently checks a signed first-cover constraint at three primes. In coefficient six it proves the E43 pairing of c304 and h40 is zero. There are 33 kernel-checked Lean research sources. Five length-five ratios and the original Justin conjecture remain open; there is no original-solution PR or acceptance.'
t=(OUT/'README.md').read_text().replace('retains 32 kernel-checked','retains 33 kernel-checked').replace('The fifteen archives','The sixteen archives')
a=t.index('## Current proof obligations');b=t.index('## Checked results retained');put(OUT/'README.md',t[:a]+'## Current proof obligations\n\n'+statement+'\n\n'+t[b:])
for n,app in [('descent/README.md','[Checkpoint eighteen](CHECKPOINT_EIGHTEEN_REVIEW.md).'),('reproduction/README.md','The sixteenth archive, '+arc.name+', contains the full finite Selmer computations, signed-direction sieve, compact representative, and the coordinate-free pairing proof and independent reviews. See CHECKPOINT_EIGHTEEN_MANIFEST.json.')]:
 with (OUT/n).open('a') as f:f.write('\n## Checkpoint eighteen\n\n'+app+'\n')
for n,title in [('checkpoint18-LANE.md','w12 — JSP-000550'),('checkpoint18-index.md','JSP-000550 / Erdős 677')]:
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
entry(R/'checkpoint18-LANE.md','research/math-fleet/workers/w12/LANE.md');entry(R/'checkpoint18-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint18-entries.json';put(target,json.dumps(entries,ensure_ascii=False));meta=dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,archive_sha256=sha(arc),entries_chars=len(target.read_text()),entries_sha256=sha(target),replays=len(receipts),original_solved=False)
dump(R/'checkpoint18-entry-meta.json',meta);print(json.dumps(meta,indent=2))
