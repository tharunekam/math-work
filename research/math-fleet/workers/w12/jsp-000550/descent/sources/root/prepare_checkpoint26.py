#!/usr/bin/env python3
"""Build the research snapshot from completed verifications only."""
from pathlib import Path
from datetime import datetime,timezone
import base64,gzip,hashlib,io,json,shutil,tarfile
R=Path(__file__).resolve().parents[1];OLD=R/'checkpoint-25';RET=Path('/tmp/jsp550-w12-retained-20261204');OUT=RET/'checkpoint-26';WORK=RET/'checkpoint26-reproduction'
PARENT='408f17a86ab1276ac1752dc138a72eb2af85261f';PREFIX='research/math-fleet/workers/w12/jsp-000550/'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def dump(p,v):put(p,json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def cp(p,q):q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
selected=set();base=R/'root';rep=base/'checkpoint26-replay'
receipts=sorted(rep.glob('*.receipt.json'))
for p in receipts:
 v=json.loads(p.read_text());assert v['returncode']==0 and v['stderr_empty'] and not v['original_solved']
 for n,h in v['source_sha256'].items():assert sha(R/n)==h,n;selected.add(R/n)
 assert sha(rep/(v['mode']+'.stdout'))==v['stdout_sha256'] and (rep/(v['mode']+'.stderr')).read_bytes()==b''
selected.update(p for p in rep.iterdir() if p.is_file())

tasks=json.loads((base/'checkpoint26-tasks.json').read_text())
assert {p.name.removesuffix('.receipt.json') for p in receipts}==set(tasks)
for n in ['prepare_checkpoint26.py','replay_checkpoint26.py','freeze_checkpoint26.py','checkpoint26-tasks.json','replay_ratio2.py','checkpoint25-publication.json','CHECKPOINT_TWENTY_SIX_REVIEW.md','PRIZE_STATUS.md']:selected.add(base/n)
leans=[]
for nm in ['SixDefectReduction']:
 src=R/'c'/(nm+'.lean');lg=src.with_suffix('.lean.log');rc=src.with_suffix('.lean.receipt.json');rr=json.loads(rc.read_text());assert rr['exit_code']==0 and rr['source_sha256_before']==rr['source_sha256_after']==sha(src) and 'error:' not in lg.read_text() and 'sorryAx' not in lg.read_text()
 selected.update([src,lg,rc]);leans.append((src,lg,rc))
selected.update(base/x for x in ['length5-main-merge.json','six-final/classify_six.py','six-final/complete.json'])
selected.update(R/'c'/x for x in ['SIX_DEFECT_SHA256SUMS','SixDefectReduction.dependencies.json','SixDefectReduction.clean-replay.json','IntervalDefect.lean','Transport.lean','GeneralDefect.lean'])
selected.update(v for v in (R/'search2/length6-independent').iterdir() if v.is_file())
for f in selected:assert f.is_file() and f.resolve().is_relative_to(R)
for d in [OUT,WORK]:
 if d.exists():shutil.rmtree(d)
shutil.copytree(OLD,OUT)
for p in sorted(selected):cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
for src,lg,rc in leans:
 cp(src,OUT/'lean'/src.name);cp(lg,OUT/'receipts'/lg.name);cp(rc,OUT/'receipts'/(src.name+'.json'))
for raw,dest in [('root/CHECKPOINT_TWENTY_SIX_REVIEW.md','descent'),('general/length6-arch/ARITHMETIC_INPUTS.md','six-term'),('c/length6-real-periods/REAL_ELLIPTIC_LOGS.md','six-term'),('search2/length6-arch/ALL_FOUR.md','six-term'),('search2/length6-arch/ELLIPTIC_CUTOFF.md','six-term'),('search2/length6-independent/INDEPENDENT_REVIEW.md','six-term'),('search2/length6-independent/INDUCTION_OBSTRUCTION.md','six-term')]:
 p=R/raw;assert p in selected;cp(p,OUT/dest/p.name)
cp(base/'CHECKPOINT_TWENTY_SIX_REVIEW.md',OUT/'six-term/README.md')
members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/CHECKPOINT_TWENTY_SIX_MANIFEST.json',members);buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tar:
 for row in members:
  data=(WORK/row['path']).read_bytes();t=tarfile.TarInfo(row['path']);t.size=len(data);t.mode=0o644;t.mtime=0;tar.addfile(t,io.BytesIO(data))
arc=OUT/'reproduction/all-six-term-lcm-repetitions.tar.gz';arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))

s=json.loads((OLD/'status.json').read_text());s.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat());s['kernel_checked_research_files']+=['lean/'+src.name for src,lg,rc in leans]
s['checkpoint_twenty_six']=dict(review='six-term/README.md',all_k6_disjoint_intervals_excluded=True,all_ordered_equal_lcm_pairs_classified=True,equal_lcm_start_pairs_zero_based=[[3,4],[5,6],[13,15]],common_lcms=[2520,27720,1627920],all_sixth_binomial_ratios_treated=['2','5/2','5','10'],large_period_digits=4500,elliptic_rank=3,number_of_elliptic_curves=4,terminal_doubled_center_power10=37,positive_original_cases_completed_in_this_lane=[5,6],length_five_research_merge=json.loads((base/'length5-main-merge.json').read_text())['merge'],arithmetic_replays=sorted(tasks))
s['checkpoint_twenty_six_reproduction_archive']=dict(file=str(arc.relative_to(OUT)),sha256=sha(arc),members=len(members),manifest='reproduction/CHECKPOINT_TWENTY_SIX_MANIFEST.json')
s['remaining_gap']='The complete original remains open for arbitrary k≥7. Cases k=5,6 are unconditional research results. Six-term repetitions have been classified, including overlaps. The k=5 result merged in the research repository, not at the prize organizer.'
assert len(s['kernel_checked_research_files'])==42 and not s['original_problem_solved'] and not s['complete_lean_solution'] and s['justin_submission'] is None and s['upstream_merge'] is None
dump(OUT/'status.json',s)
statement='The complete [five-term](five-term/README.md) and [six-term](six-term/README.md) theorems prove that disjoint blocks of these lengths have distinct LCMs. At length six the only repetitions are the three overlapping pairs in the table. The arbitrary-length prize problem remains open. There are 42 kernel-checked Lean research sources; the full proofs use written mathematics and computational certificates.'
t=(OUT/'README.md').read_text().replace('The twenty-three archives','The twenty-four archives').replace('retains 41 kernel-checked','retains 42 kernel-checked')
left=t.index('## Current result and original target');right=t.index('For the original problem',left)
t=t[:left]+'## Current result and original target\n\n'+statement+'\n\n'+t[right:]
a=t.index('## Current proof obligations');b=t.index('## Checked results retained');put(OUT/'README.md',t[:a]+'## Current proof obligations\n\n'+statement+'\n\n'+t[b:])
for n,app in [('descent/README.md','[Checkpoint 26](CHECKPOINT_TWENTY_SIX_REVIEW.md).'),('reproduction/README.md','The twenty-fourth archive, '+arc.name+', contains the complete six-term proof including the exact reduction in Lean, four elliptic models, eight lattices and two independent terminal enumerations with their receipts. See CHECKPOINT_TWENTY_SIX_MANIFEST.json.')]:
 with (OUT/n).open('a') as f:f.write('\n## Checkpoint 26\n\n'+app+'\n')
for n,title in [('checkpoint26-LANE.md','w12 — JSP-000550'),('checkpoint26-index.md','JSP-000550 / Erdős 677')]:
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
entry(R/'checkpoint26-LANE.md','research/math-fleet/workers/w12/LANE.md');entry(R/'checkpoint26-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint26-entries.json';put(target,json.dumps(entries,ensure_ascii=False));meta=dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,archive_sha256=sha(arc),entries_chars=len(target.read_text()),entries_sha256=sha(target),replays=len(receipts),original_solved=False)
dump(R/'checkpoint26-entry-meta.json',meta);print(json.dumps(meta,indent=2))
