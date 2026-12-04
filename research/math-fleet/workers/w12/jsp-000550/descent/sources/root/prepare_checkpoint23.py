#!/usr/bin/env python3
"""Build the research snapshot from completed verifications only."""
from pathlib import Path
from datetime import datetime,timezone
import base64,gzip,hashlib,io,json,shutil,tarfile
R=Path(__file__).resolve().parents[1];OLD=R/'checkpoint-22';RET=Path('/tmp/jsp550-w12-retained-20261204');OUT=RET/'checkpoint-23';WORK=RET/'checkpoint23-reproduction'
PARENT='75e11823ecc26465056efbfad53903287015e9da';PREFIX='research/math-fleet/workers/w12/jsp-000550/'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def dump(p,v):put(p,json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def cp(p,q):q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
selected=set();base=R/'root';rep=base/'checkpoint23-replay'
receipts=sorted(rep.glob('*.receipt.json'))
for p in receipts:
 v=json.loads(p.read_text());assert v['returncode']==0 and v['stderr_empty'] and not v['original_solved']
 for n,h in v['source_sha256'].items():assert sha(R/n)==h,n;selected.add(R/n)
 assert sha(rep/(v['mode']+'.stdout'))==v['stdout_sha256'] and (rep/(v['mode']+'.stderr')).read_bytes()==b''
selected.update(p for p in rep.iterdir() if p.is_file())

tasks=json.loads((base/'checkpoint23-tasks.json').read_text())
assert {p.name.removesuffix('.receipt.json') for p in receipts}==set(tasks)
for n in ['prepare_checkpoint23.py','replay_checkpoint23.py','freeze_checkpoint23.py','checkpoint23-tasks.json','replay_ratio2.py','checkpoint22-publication.json','CHECKPOINT_TWENTY_THREE_REVIEW.md','PRIZE_STATUS.md']:selected.add(base/n)
leans=[]
for nm in ['GaudronCutoff']:
 src=base/'lean'/(nm+'.lean');lg=src.with_suffix('.lean.log');rc=src.with_suffix('.lean.receipt.json');rr=json.loads(rc.read_text());assert rr['exit_code']==0 and rr['source_sha256_before']==rr['source_sha256_after']==sha(src) and 'error:' not in lg.read_text() and 'sorryAx' not in lg.read_text()
 selected.update([src,lg,rc]);leans.append((src,lg,rc))
for f in selected:assert f.is_file() and f.resolve().is_relative_to(R)
for d in [OUT,WORK]:
 if d.exists():shutil.rmtree(d)
shutil.copytree(OLD,OUT)
for p in sorted(selected):cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
for src,lg,rc in leans:
 cp(src,OUT/'lean'/src.name);cp(lg,OUT/'receipts'/lg.name);cp(rc,OUT/'receipts'/(src.name+'.json'))
for raw,dest in [('root/CHECKPOINT_TWENTY_THREE_REVIEW.md','descent'),('root/arch-height/NUMERIC_ENDPOINT.md','ratio-two'),('search2/ratio2-explicit-gaudron/ARITHMETIC_INPUTS.md','ratio-two'),('search2/ratio2-projective-heights/PROJECTIVE_HEIGHT.md','ratio-two'),('search2/ratio2-arch-lll/TWO_STAGE.md','ratio-two'),('c/ratio2-real-periods/REAL_PERIODS.md','ratio-two'),('c/ratio2-real-periods/HIGH_PRECISION.md','ratio-two'),('general/ratio2/nonmatching/selmer-chabauty/CONDITIONAL_TWO.md','ratio-two')]:
 p=R/raw;assert p in selected;cp(p,OUT/dest/p.name)
members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/CHECKPOINT_TWENTY_THREE_MANIFEST.json',members);buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tar:
 for row in members:
  data=(WORK/row['path']).read_bytes();t=tarfile.TarInfo(row['path']);t.size=len(data);t.mode=0o644;t.mtime=0;tar.addfile(t,io.BytesIO(data))
arc=OUT/'reproduction/double-fifth-binomial-complete.tar.gz';arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))

s=json.loads((OLD/'status.json').read_text());s.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat());s['kernel_checked_research_files']+=['lean/'+src.name for src,lg,rc in leans]
s['checkpoint_twenty_three']=dict(review='descent/CHECKPOINT_TWENTY_THREE_REVIEW.md',coefficient_two_completely_excluded=True,positive_center_solutions=[[7,8]],positive_binomial_index_pairs_earlier_later=[[9,10]],gaudron_initial_log_center_exponent=3725,analytic_decimal_places=8500,lattice_binary_scales=[28000,384],early_center_upper_power10=47,independent_finite_direction_counts=[1500,6538],arithmetic_replays=sorted(tasks))
s['checkpoint_twenty_three_reproduction_archive']=dict(file=str(arc.relative_to(OUT)),sha256=sha(arc),members=len(members),manifest='reproduction/CHECKPOINT_TWENTY_THREE_MANIFEST.json')
s['remaining_gap']='For k=5, four coefficient cases (3/2, 4, 6, 12) remain at this checkpoint. The original arbitrary-length conjecture remains open.'
assert len(s['kernel_checked_research_files'])==39 and not s['original_problem_solved'] and not s['complete_lean_solution'] and s['justin_submission'] is None and s['upstream_merge'] is None
dump(OUT/'status.json',s)
statement='[Checkpoint 23](descent/CHECKPOINT_TWENTY_THREE_REVIEW.md) classifies all positive fifth binomial coefficients in ratio 2: the only pair with N>M≥5 is (10,9). Coefficient 2 at interval length five is therefore completely excluded for disjoint intervals. Four coefficient cases and the arbitrary-length original remain open. There are 39 kernel-checked Lean research sources, including exact numerical steps; the full analytic proof is a written and computational result.'
t=(OUT/'README.md').read_text().replace('The twenty archives','The twenty-one archives').replace('retains 38 kernel-checked','retains 39 kernel-checked')
a=t.index('## Current proof obligations');b=t.index('## Checked results retained');put(OUT/'README.md',t[:a]+'## Current proof obligations\n\n'+statement+'\n\n'+t[b:])
for n,app in [('descent/README.md','[Checkpoint 23](CHECKPOINT_TWENTY_THREE_REVIEW.md).'),('reproduction/README.md','The twenty-first archive, '+arc.name+', contains the explicit height cutoff, rigorous high-precision periods, two integer lattice reductions, two endpoint enumerations and an independent conditional dyadic calculation with their receipts. See CHECKPOINT_TWENTY_THREE_MANIFEST.json.')]:
 with (OUT/n).open('a') as f:f.write('\n## Checkpoint 23\n\n'+app+'\n')
for n,title in [('checkpoint23-LANE.md','w12 — JSP-000550'),('checkpoint23-index.md','JSP-000550 / Erdős 677')]:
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
entry(R/'checkpoint23-LANE.md','research/math-fleet/workers/w12/LANE.md');entry(R/'checkpoint23-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint23-entries.json';put(target,json.dumps(entries,ensure_ascii=False));meta=dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,archive_sha256=sha(arc),entries_chars=len(target.read_text()),entries_sha256=sha(target),replays=len(receipts),original_solved=False)
dump(R/'checkpoint23-entry-meta.json',meta);print(json.dumps(meta,indent=2))
