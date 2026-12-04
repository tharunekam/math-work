#!/usr/bin/env python3
"""Build the research snapshot from completed verifications only."""
from pathlib import Path
from datetime import datetime,timezone
import base64,gzip,hashlib,io,json,shutil,tarfile
R=Path(__file__).resolve().parents[1];OLD=R/'checkpoint-26';RET=Path('/tmp/jsp550-w12-retained-20261204');OUT=RET/'checkpoint-27';WORK=RET/'checkpoint27-reproduction'
PARENT='dc080f8a8ce6916fd473d8c0d04c9170819e2889';PREFIX='research/math-fleet/workers/w12/jsp-000550/'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def dump(p,v):put(p,json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def cp(p,q):q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
selected=set();base=R/'root';rep=base/'checkpoint27-replay'
receipts=sorted(rep.glob('*.receipt.json'))
for p in receipts:
 v=json.loads(p.read_text());assert v['returncode']==0 and v['stderr_empty'] and not v['original_solved']
 for n,h in v['source_sha256'].items():assert sha(R/n)==h,n;selected.add(R/n)
 assert sha(rep/(v['mode']+'.stdout'))==v['stdout_sha256'] and (rep/(v['mode']+'.stderr')).read_bytes()==b''
selected.update(p for p in rep.iterdir() if p.is_file())

tasks=json.loads((base/'checkpoint27-tasks.json').read_text())
assert {p.name.removesuffix('.receipt.json') for p in receipts}==set(tasks)
for n in ['prepare_checkpoint27.py','replay_checkpoint27.py','freeze_checkpoint27.py','checkpoint27-tasks.json','replay_ratio2.py','checkpoint26-publication.json','CHECKPOINT_TWENTY_SEVEN_REVIEW.md','PRIZE_STATUS.md']:selected.add(base/n)
leans=[]
for nm in ['SevenLocalDefect','SeamDivisors']:
 src=R/'c'/(nm+'.lean');lg=src.with_suffix('.lean.log');rc=src.with_suffix('.lean.receipt.json');rr=json.loads(rc.read_text());assert rr['exit_code']==0 and rr['source_sha256_before']==rr['source_sha256_after']==sha(src) and 'error:' not in lg.read_text() and 'sorryAx' not in lg.read_text()
 selected.update([src,lg,rc]);leans.append((src,lg,rc))
selected.update(base/x for x in ['length5-main-merge.json','length6-main-merge.json'])
selected.update(R/'c'/x for x in ['SevenLocalDefect.dependencies.json','SEVEN_LOCAL_DEFECT_SHA256SUMS','IntervalDefect.lean','Transport.lean','GeneralDefect.lean','PeriodicDefect.lean'])
for f in selected:assert f.is_file() and f.resolve().is_relative_to(R)
for d in [OUT,WORK]:
 if d.exists():shutil.rmtree(d)
shutil.copytree(OLD,OUT)
for p in sorted(selected):cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
for src,lg,rc in leans:
 cp(src,OUT/'lean'/src.name);cp(lg,OUT/'receipts'/lg.name);cp(rc,OUT/'receipts'/(src.name+'.json'))
for raw in ['general/length7-support/FULL_SUPPORT.md','general/length7-factors/GEOMETRIC_SIMPLICITY.md','general/length7-poles/INFINITY.md','c/length7-local/LOCAL_FEASIBILITY.md','root/shifted-rows/ROWS.md','root/shifted-rows/overlaps.json']:
 p=R/raw;assert p in selected;cp(p,OUT/'seven-term'/p.name)
cp(base/'CHECKPOINT_TWENTY_SEVEN_REVIEW.md',OUT/'seven-term/README.md')
cp(base/'CHECKPOINT_TWENTY_SEVEN_REVIEW.md',OUT/'descent/CHECKPOINT_TWENTY_SEVEN_REVIEW.md')
members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/CHECKPOINT_TWENTY_SEVEN_MANIFEST.json',members);buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tar:
 for row in members:
  data=(WORK/row['path']).read_bytes();t=tarfile.TarInfo(row['path']);t.size=len(data);t.mode=0o644;t.mtime=0;tar.addfile(t,io.BytesIO(data))
arc=OUT/'reproduction/seven-term-and-all-shifts-to-sixty.tar.gz';arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))

s=json.loads((OLD/'status.json').read_text());s.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat());s['kernel_checked_research_files']+=['lean/'+src.name for src,lg,rc in leans]
s['checkpoint_twenty_seven']=dict(review='seven-term/README.md',all_disjoint_start_displacements_through=60,complete_overlap_lengths_through=60,number_of_overlap_pairs=24777,seven_term_distinct_prime_lower_bound=49,cell_product_strictly_greater_than=10**11,local_feasible_seven_term_ratios=22,geometrically_simple_quotients=22,all_seven_term_integral_points_classified=False,original_arbitrary_k_solved=False,arithmetic_replays=sorted(tasks),math_work_main_merges=[json.loads((base/f'length{k}-main-merge.json').read_text())['merge'] for k in (5,6)])
s['checkpoint_twenty_seven_reproduction_archive']=dict(file=str(arc.relative_to(OUT)),sha256=sha(arc),members=len(members),manifest='reproduction/CHECKPOINT_TWENTY_SEVEN_MANIFEST.json')
s['remaining_gap']='The complete original remains open for unrestricted disjoint blocks when k≥7 and the displacement is greater than 60. At k=7 the 49 large cell conditions, local solubility and simplicity describe the gap; no all-height disjoint proof or counterexample.'
assert len(s['kernel_checked_research_files'])==44 and not s['original_problem_solved'] and not s['complete_lean_solution'] and s['justin_submission'] is None and s['upstream_merge'] is None
dump(OUT/'status.json',s)
statement='The complete [five-term](five-term/README.md) and [six-term](six-term/README.md) results are merged into math-work main. The [next theorem](seven-term/README.md) excludes disjoint collisions at every displacement through 60 without bounding the starts and forces 49 distinct primes in every possible length-seven disjoint collision. The exact seven-term defect and all-length seam lemmas bring the retained Lean source count to 44. The arbitrary-length prize problem remains open.'
t=(OUT/'README.md').read_text().replace('The twenty-four archives','The twenty-five archives').replace('retains 42 kernel-checked','retains 44 kernel-checked')
left=t.index('## Current result and original target');right=t.index('For the original problem',left)
t=t[:left]+'## Current result and original target\n\n'+statement+'\n\n'+t[right:]
a=t.index('## Current proof obligations');b=t.index('## Checked results retained');put(OUT/'README.md',t[:a]+'## Current proof obligations\n\n'+statement+'\n\n'+t[b:])
for n,app in [('descent/README.md','[Checkpoint 27](CHECKPOINT_TWENTY_SEVEN_REVIEW.md).'),('reproduction/README.md','The twenty-fifth archive, '+arc.name+', contains all six seven-term/shift certificates including independent original-LCM enumeration, both merge receipts, and two new checked Lean files. See CHECKPOINT_TWENTY_SEVEN_MANIFEST.json.')]:
 with (OUT/n).open('a') as f:f.write('\n## Checkpoint 27\n\n'+app+'\n')
for n,title in [('checkpoint27-LANE.md','w12 — JSP-000550'),('checkpoint27-index.md','JSP-000550 / Erdős 677')]:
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
entry(R/'checkpoint27-LANE.md','research/math-fleet/workers/w12/LANE.md');entry(R/'checkpoint27-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint27-entries.json';put(target,json.dumps(entries,ensure_ascii=False));meta=dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,archive_sha256=sha(arc),entries_chars=len(target.read_text()),entries_sha256=sha(target),replays=len(receipts),original_solved=False)
dump(R/'checkpoint27-entry-meta.json',meta);print(json.dumps(meta,indent=2))
