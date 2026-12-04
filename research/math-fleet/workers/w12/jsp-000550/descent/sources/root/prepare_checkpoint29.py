#!/usr/bin/env python3
"""Build the research snapshot from completed verifications only."""
from pathlib import Path
from datetime import datetime,timezone
import base64,gzip,hashlib,io,json,shutil,tarfile
R=Path(__file__).resolve().parents[1];OLD=R/'checkpoint-28';RET=Path('/tmp/jsp550-w12-retained-20261204');OUT=RET/'checkpoint-29';WORK=RET/'checkpoint29-reproduction'
PARENT='86982321ee793bf21d9e7c5a8133d9b572545925';PREFIX='research/math-fleet/workers/w12/jsp-000550/'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def dump(p,v):put(p,json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def cp(p,q):q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
selected=set();base=R/'root';rep=base/'checkpoint29-replay'
receipts=sorted(rep.glob('*.receipt.json'))
for p in receipts:
 v=json.loads(p.read_text());assert v['returncode']==0 and v['stderr_empty'] and not v['original_solved']
 for n,h in v['source_sha256'].items():assert sha(R/n)==h,n;selected.add(R/n)
 assert sha(rep/(v['mode']+'.stdout'))==v['stdout_sha256'] and (rep/(v['mode']+'.stderr')).read_bytes()==b''
selected.update(p for p in rep.iterdir() if p.is_file())

tasks=json.loads((base/'checkpoint29-tasks.json').read_text())
assert {p.name.removesuffix('.receipt.json') for p in receipts}==set(tasks)
for n in ['prepare_checkpoint29.py','replay_checkpoint29.py','freeze_checkpoint29.py','checkpoint29-tasks.json','replay_ratio2.py','checkpoint28-publication.json','CHECKPOINT_TWENTY_NINE_REVIEW.md','PRIZE_STATUS.md']:selected.add(base/n)
leans=[]
for nm in ['CertifiedOverlap']:
 src=R/'c'/(nm+'.lean');lg=src.with_suffix('.lean.log');rc=src.with_suffix('.lean.receipt.json');rr=json.loads(rc.read_text());assert rr['exit_code']==0 and rr['source_sha256_before']==rr['source_sha256_after']==sha(src) and 'error:' not in lg.read_text() and 'sorryAx' not in lg.read_text()
 selected.update([src,lg,rc]);leans.append((src,lg,rc))
selected.update(base/x for x in ['length5-main-merge.json','length6-main-merge.json','supplement-main-merge.json'])
for f in selected:assert f.is_file() and f.resolve().is_relative_to(R)
for d in [OUT,WORK]:
 if d.exists():shutil.rmtree(d)
shutil.copytree(OLD,OUT)
for p in sorted(selected):cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
for src,lg,rc in leans:
 cp(src,OUT/'lean'/src.name);cp(lg,OUT/'receipts'/lg.name);cp(rc,OUT/'receipts'/(src.name+'.json'))
for raw,dest in [('general/last-two-review/REVIEW.md','five-term/binomial-ratios/INDEPENDENT_REVIEW.md'),('search2/length7-pencil/GENERIC_GRID.md','seven-term/GENERIC_GRID.md'),('search2/length7-pencil/finite.json','seven-term/finite-specializations.json'),('c/gaudron-audit/GAUDRON_REVIEW.md','reviews/GAUDRON_AUDIT.md'),('root/certified-overlap/clean.json','receipts/CertifiedOverlap.clean-rebuild.json'),('root/supplement-main-merge.json','receipts/supplement-main-merge.json')]:
 p=R/raw
 if p.is_file() and p in selected:cp(p,OUT/dest)
cp(base/'CHECKPOINT_TWENTY_NINE_REVIEW.md',OUT/'descent/CHECKPOINT_TWENTY_NINE_REVIEW.md')
members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/CHECKPOINT_TWENTY_NINE_MANIFEST.json',members);buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tar:
 for row in members:
  data=(WORK/row['path']).read_bytes();t=tarfile.TarInfo(row['path']);t.size=len(data);t.mode=0o644;t.mtime=0;tar.addfile(t,io.BytesIO(data))
arc=OUT/'reproduction/kernel-overlaps-and-specialization-receipts.tar.gz';arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))

s=json.loads((OLD/'status.json').read_text());s.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat());s['kernel_checked_research_files']+=['lean/'+src.name for src,lg,rc in leans]
s['checkpoint_twenty_nine']=dict(review='descent/CHECKPOINT_TWENTY_NINE_REVIEW.md',math_work_main_merges={str(v['number']):v['merge'] for v in [json.loads((base/f).read_text()) for f in ['length5-main-merge.json','length6-main-merge.json','supplement-main-merge.json']]},unbounded_start_kernel_overlap_classification_lengths=[5,6,7],maximum_additional_intervening_terms_kernel_checked=2,exhaustive_seven_term_disjoint=False,all_seven_term_rational_groups_determined=False,arithmetic_replays=sorted(tasks))
s['checkpoint_twenty_nine_reproduction_archive']=dict(file=str(arc.relative_to(OUT)),sha256=sha(arc),members=len(members),manifest='reproduction/CHECKPOINT_TWENTY_NINE_MANIFEST.json')
s['remaining_gap']='The complete original remains open for unrestricted disjoint blocks when k≥7 and the displacement is greater than 65k+1. At k=7 the 49 large cell conditions, local solubility and simplicity describe the gap; no all-height disjoint proof or counterexample.'
assert len(s['kernel_checked_research_files'])==45 and not s['original_problem_solved'] and not s['complete_lean_solution'] and s['justin_submission'] is None and s['upstream_merge'] is None
dump(OUT/'status.json',s)
statement='The complete [five-term](five-term/README.md) and [six-term](six-term/README.md) results are merged into math-work main. [All seven unrestricted fifth-binomial ratios](five-term/binomial-ratios/README.md) are now classified. The [seven-term research](seven-term/README.md) forces at least 49 primes, and all 22 quotient Jacobians have rank at least six. All three research PRs are merged, and the [new kernel certificate](lean/CertifiedOverlap.lean) brings the retained Lean source count to 45. The arbitrary-length prize problem remains open.'
t=(OUT/'README.md').read_text().replace('The twenty-six archives','The twenty-seven archives').replace('retains 44 kernel-checked','retains 45 kernel-checked')
left=t.index('## Current result and original target');right=t.index('For the original problem',left)
t=t[:left]+'## Current result and original target\n\n'+statement+'\n\n'+t[right:]
a=t.index('## Current proof obligations');b=t.index('## Checked results retained');put(OUT/'README.md',t[:a]+'## Current proof obligations\n\n'+statement+'\n\n'+t[b:])
for n,app in [('descent/README.md','[Checkpoint 29](CHECKPOINT_TWENTY_NINE_REVIEW.md).'),('reproduction/README.md','The twenty-seventh archive, '+arc.name+', contains the kernel overlap recheck, arithmetic audits, generic pencil and specialized finite-field receipts. See CHECKPOINT_TWENTY_NINE_MANIFEST.json.')]:
 with (OUT/n).open('a') as f:f.write('\n## Checkpoint 29\n\n'+app+'\n')
for n,title in [('checkpoint29-LANE.md','w12 — JSP-000550'),('checkpoint29-index.md','JSP-000550 / Erdős 677')]:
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
entry(R/'checkpoint29-LANE.md','research/math-fleet/workers/w12/LANE.md');entry(R/'checkpoint29-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint29-entries.json';put(target,json.dumps(entries,ensure_ascii=False));meta=dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,archive_sha256=sha(arc),entries_chars=len(target.read_text()),entries_sha256=sha(target),replays=len(receipts),original_solved=False)
dump(R/'checkpoint29-entry-meta.json',meta);print(json.dumps(meta,indent=2))
