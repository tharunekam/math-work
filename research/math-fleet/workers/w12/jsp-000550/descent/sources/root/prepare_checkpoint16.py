#!/usr/bin/env python3
"""Build the research snapshot from completed verifications only."""
from pathlib import Path
from datetime import datetime,timezone
import base64,gzip,hashlib,io,json,shutil,tarfile
R=Path(__file__).resolve().parents[1];OLD=R/'checkpoint-15';OUT=R/'checkpoint-16';WORK=R/'checkpoint16-reproduction'
PARENT='6ad0371cb148fed737ecb9212e0fc2c1b6aef0f1';PREFIX='research/math-fleet/workers/w12/jsp-000550/'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def dump(p,v):put(p,json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def cp(p,q):q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
selected=set();base=R/'root';rep=base/'checkpoint16-replay'
receipts=sorted(rep.glob('*.receipt.json'))
for p in receipts:
 v=json.loads(p.read_text());assert v['returncode']==0 and v['stderr_empty'] and not v['original_solved']
 for n,h in v['source_sha256'].items():assert sha(R/n)==h,n;selected.add(R/n)
 assert sha(rep/(v['mode']+'.stdout'))==v['stdout_sha256'] and (rep/(v['mode']+'.stderr')).read_bytes()==b''
selected.update(p for p in rep.iterdir() if p.is_file())
for n in ['prepare_checkpoint16.py','replay_checkpoint16.py','replay_ratio2.py','checkpoint15-publication.json','CHECKPOINT_SIXTEEN_REVIEW.md','PRIZE_STATUS.md']:selected.add(base/n)
for dirn in ['twist-transfer','compatible-projection']:
 selected.update(p for p in (base/dirn).iterdir() if p.is_file())
tr=json.loads((base/'twist-transfer/trace-control.receipt.json').read_text());assert tr['returncode']==0 and tr['stderr_empty']
for n,h in tr['source_sha256'].items():assert sha(R/n)==h;selected.add(R/n)
assert sha(base/'twist-transfer/trace-control.stdout')==tr['stdout_sha256'] and (base/'twist-transfer/trace-control.stderr').read_bytes()==b''
mag=base/'magma-brave/checkpoint16-receipt.json';selected.add(mag);magma=json.loads(mag.read_text())
for row in magma['rows']:
 for k in ['input','output']:
  p=R/row[k];assert sha(p)==row[k+'_sha256'];selected.add(p)
src=base/'lean-projection-replay/CompatibleProjection.lean';lg=src.with_suffix('.lean.log');rc=src.with_suffix('.lean.receipt.json');rr=json.loads(rc.read_text())
assert rr['exit_code']==0 and rr['source_sha256_after']==rr['source_sha256_before']==sha(src) and 'sorryAx' not in lg.read_text() and 'error' not in lg.read_text()
selected.update([src,lg,rc,base/'lean-projection-replay/CompatibleProjection.prerequisites.json',base/'lean-projection-replay/DoubleProjection.prerequisites.json'])
if (base/'checkpoint16-extra.json').exists():
 for n,h in json.loads((base/'checkpoint16-extra.json').read_text()).items():assert sha(R/n)==h;selected.add(R/n)
 selected.add(base/'checkpoint16-extra.json')
for f in selected:assert f.is_file() and f.resolve().is_relative_to(R)
for d in [OUT,WORK]:
 if d.exists():shutil.rmtree(d)
shutil.copytree(OLD,OUT)
for p in sorted(selected):cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
cp(src,OUT/'lean'/src.name);cp(lg,OUT/'receipts'/lg.name);cp(rc,OUT/'receipts/CompatibleProjection.lean.json')
cp(base/'CHECKPOINT_SIXTEEN_REVIEW.md',OUT/'descent/CHECKPOINT_SIXTEEN_REVIEW.md');cp(base/'twist-transfer/TWIST_TRANSFER.md',OUT/'ratio-six/TWIST_TRANSFER.md');cp(base/'compatible-projection/COMPATIBLE_PROJECTION.md',OUT/'all-length/COMPATIBLE_PROJECTION.md')
members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/CHECKPOINT_SIXTEEN_MANIFEST.json',members);buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tar:
 for row in members:
  data=(WORK/row['path']).read_bytes();t=tarfile.TarInfo(row['path']);t.size=len(data);t.mode=0o644;t.mtime=0;tar.addfile(t,io.BytesIO(data))
arc=OUT/'reproduction/trace-ideal-relations-and-compatible-projections.tar.gz';arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))
s=json.loads((OLD/'status.json').read_text());s.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat());s['kernel_checked_research_files'].append('lean/CompatibleProjection.lean')
summary=json.loads((base/'compatible-projection/controls.json').read_text());s['checkpoint_sixteen']=dict(research_review='descent/CHECKPOINT_SIXTEEN_REVIEW.md',prime_power_diamond_iff=True,independent_finite_controls=summary,arithmetic_replays=[json.loads(p.read_text())['mode'] for p in receipts],trace_of_quadratic_point='B40',anti_invariant_twist_image='-B43',known_trace_class='b',h40_or_c_selmer_corestriction_proved=False,intended_pairing=None,degree36_principals=436,projected_valuation_rank=432,remaining_new_S_unit=False,brave_runs=magma['rows'],ruling_choices=93)
if (base/'checkpoint16-results.json').exists():s['checkpoint_sixteen'].update(json.loads((base/'checkpoint16-results.json').read_text()))
s['checkpoint_sixteen_reproduction_archive']=dict(file=str(arc.relative_to(OUT)),sha256=sha(arc),members=len(members),manifest='reproduction/CHECKPOINT_SIXTEEN_MANIFEST.json')
assert len(s['kernel_checked_research_files'])==31 and not s['original_problem_solved'] and not s['complete_lean_solution'] and s['upstream_merge'] is None and s['justin_submission'] is None
dump(OUT/'status.json',s)
statement='[Checkpoint sixteen](descent/CHECKPOINT_SIXTEEN_REVIEW.md) gives an exact compatibility theorem for common prime powers, an explicit quadratic transfer control and independently checked degree-36 ideal relations. The coefficient-two ruling and coefficient-six norm reductions have their exact current scope in the review. The lane now has 31 kernel-checked research sources. Five full length-five cases and arbitrary lengths remain unresolved. No complete Justin submission, acceptance or upstream solution merge is recorded.'
t=(OUT/'README.md').read_text().replace('retains 30 kernel-checked','retains 31 kernel-checked').replace('The thirteen archives','The fourteen archives')
a=t.index('## Current proof obligations');b=t.index('## Checked results retained');put(OUT/'README.md',t[:a]+'## Current proof obligations\n\n'+statement+'\n\n'+t[b:])
for n,app in [('descent/README.md','[Checkpoint sixteen](CHECKPOINT_SIXTEEN_REVIEW.md).'),('reproduction/README.md','Extract the fourteenth archive, '+arc.name+', over the retained earlier sources. All members and hashes appear in CHECKPOINT_SIXTEEN_MANIFEST.json.')]:
 with (OUT/n).open('a') as f:f.write('\n## Checkpoint sixteen\n\n'+app+'\n')
for n,title in [('checkpoint16-LANE.md','w12 — JSP-000550'),('checkpoint16-index.md','JSP-000550 / Erdős 677')]:
 put(R/n,'# '+title+'\n\nThe sole active lane is research/math-fleet/w12-justin-20261204, coordinated by [issue 59](https://github.com/tharunekam/math-work/issues/59) and operations key justin-sun:jsp-000550. Read the branch checkpoint, claim and live lease before proceeding.\n\n'+statement.replace('(descent/', '(https://github.com/tharunekam/math-work/blob/research/math-fleet/w12-justin-20261204/'+PREFIX+'descent/')+'\n')
files=[p for p in sorted(OUT.rglob('*')) if p.is_file() and p.name!='MANIFEST.json']
dump(OUT/'MANIFEST.json',[dict(path=str(p.relative_to(OUT)),sha256=sha(p),bytes=p.stat().st_size) for p in files])
entries=[]
def entry(p,target):
 b=p.read_bytes();bi=p.suffix=='.gz'
 if not bi:assert not any(c<32 and c not in (9,10,13) for c in b),p
 entries.append(dict(path=target,mode='100644',type='blob',expected_git_blob_sha=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),encoding='base64' if bi else 'utf-8',content=base64.b64encode(b).decode() if bi else p.read_text()))
for p in sorted(OUT.rglob('*')):
 if p.is_file() and (not (OLD/p.relative_to(OUT)).exists() or p.read_bytes()!=(OLD/p.relative_to(OUT)).read_bytes()):entry(p,PREFIX+str(p.relative_to(OUT)))
entry(R/'checkpoint16-LANE.md','research/math-fleet/workers/w12/LANE.md');entry(R/'checkpoint16-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint16-entries.json';put(target,json.dumps(entries,ensure_ascii=False));meta=dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,archive_sha256=sha(arc),entries_chars=len(target.read_text()),entries_sha256=sha(target),replays=len(receipts),original_solved=False)
dump(R/'checkpoint16-entry-meta.json',meta);print(json.dumps(meta,indent=2))
