#!/usr/bin/env python3
"""Build the research snapshot from completed verifications only."""
from pathlib import Path
from datetime import datetime,timezone
import base64,gzip,hashlib,io,json,shutil,tarfile
R=Path(__file__).resolve().parents[1];OLD=R/'checkpoint-20';RET=Path('/tmp/jsp550-w12-retained-20261204');OUT=RET/'checkpoint-21';WORK=RET/'checkpoint21-reproduction'
PARENT='34ead219cf164c62ef39d7bd94c9e1e056257216';PREFIX='research/math-fleet/workers/w12/jsp-000550/'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def dump(p,v):put(p,json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def cp(p,q):q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
selected=set();base=R/'root';rep=base/'checkpoint21-replay'
receipts=sorted(rep.glob('*.receipt.json'))
for p in receipts:
 v=json.loads(p.read_text());assert v['returncode']==0 and v['stderr_empty'] and not v['original_solved']
 for n,h in v['source_sha256'].items():assert sha(R/n)==h,n;selected.add(R/n)
 assert sha(rep/(v['mode']+'.stdout'))==v['stdout_sha256'] and (rep/(v['mode']+'.stderr')).read_bytes()==b''
selected.update(p for p in rep.iterdir() if p.is_file())

tasks=json.loads((base/'checkpoint21-tasks.json').read_text())
assert {p.name.removesuffix('.receipt.json') for p in receipts}==set(tasks)
for n in ['prepare_checkpoint21.py','replay_checkpoint21.py','freeze_checkpoint21.py','checkpoint21-tasks.json','replay_ratio2.py','checkpoint20-publication.json','checkpoint21-disk-receipt.json','CHECKPOINT_TWENTY_ONE_REVIEW.md','PRIZE_STATUS.md','three-lift/CENTER_SQUARES.md','three-lift/CONGRUENCE216.md']:selected.add(base/n)
leans=[]
for nm in ['Center216','OverlapClass']:
 src=base/'lean'/(nm+'.lean');lg=src.with_suffix('.lean.log');rc=src.with_suffix('.lean.receipt.json');rr=json.loads(rc.read_text());assert rr['exit_code']==0 and rr['source_sha256_before']==rr['source_sha256_after']==sha(src) and 'error:' not in lg.read_text() and 'sorryAx' not in lg.read_text()
 selected.update([src,lg,rc]);leans.append((src,lg,rc))
for f in selected:assert f.is_file() and f.resolve().is_relative_to(R)
for d in [OUT,WORK]:
 if d.exists():shutil.rmtree(d)
shutil.copytree(OLD,OUT)
for p in sorted(selected):cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
for src,lg,rc in leans:
 cp(src,OUT/'lean'/src.name);cp(lg,OUT/'receipts'/lg.name);cp(rc,OUT/'receipts'/(src.name+'.json'))
for raw,dest in [('root/CHECKPOINT_TWENTY_ONE_REVIEW.md','descent'),('root/three-lift/CONGRUENCE216.md','ratio-two'),('root/three-lift/CENTER_SQUARES.md','ratio-two'),('general/ratio2/nonmatching/second-pairing/NONZERO_PAIRING.md','ratio-two'),('search2/ratio2-joint-norm/JOINT_NORMS.md','ratio-two'),('search2/ratio2-strip-barrier/STRIP_BARRIER.md','ratio-two'),('c/ratio6/new-partner/four-cover/FOUR_COVER.md','ratio-six')]:
 p=R/raw;assert p in selected;cp(p,OUT/dest/p.name)
members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/CHECKPOINT_TWENTY_ONE_MANIFEST.json',members);buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tar:
 for row in members:
  data=(WORK/row['path']).read_bytes();t=tarfile.TarInfo(row['path']);t.size=len(data);t.mode=0o644;t.mtime=0;tar.addfile(t,io.BytesIO(data))
arc=OUT/'reproduction/mod216-and-nonzero-pairings.tar.gz';arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))

s=json.loads((OLD/'status.json').read_text());s.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat());s['kernel_checked_research_files']+=['lean/'+src.name for src,lg,rc in leans]
s['checkpoint_twenty_one']=dict(review='descent/CHECKPOINT_TWENTY_ONE_REVIEW.md',coefficient_two_divisor_of_7m_minus_8n_minus_3=3238490244439584,coefficient_two_divisor_of_gap_squared_minus_one=1079496748146528,zero_linear_form_only_overlap=True,unique_J_class_mod216=[2,0,1,214],nonzero_CT_pairing_masks=[2277420,10649644],nonmatching_vector=[13860996,512171],known_eight_pairing_rank=2,rank_E7_lower=5,rank_E7_upper='6+c',rank_E7_when_c_zero=[5,6],joint_E4_control_norm_mod_doubling_count=4,quadratic_field_Selmer_dimension_bounds=['12+c','14+2c'],coefficient_six_b_lifts_to_Sel4=True,coefficient_six_b_universal_two_pairing_row_zero=True,coefficient_six_four_Selmer_order_lower=256,original_integral_points_classified=False,arithmetic_replays=sorted(tasks))
s['checkpoint_twenty_one_reproduction_archive']=dict(file=str(arc.relative_to(OUT)),sha256=sha(arc),members=len(members),manifest='reproduction/CHECKPOINT_TWENTY_ONE_MANIFEST.json')
s['remaining_gap']='Five full length-five ratios and arbitrary length remain open. No global upper height bound or complete surviving signed point determination. No original-solution PR or prize submission.'
assert len(s['kernel_checked_research_files'])==37 and not s['original_problem_solved'] and not s['complete_lean_solution'] and s['justin_submission'] is None and s['upstream_merge'] is None
dump(OUT/'status.json',s)
statement='[Checkpoint 21](descent/CHECKPOINT_TWENTY_ONE_REVIEW.md) proves that in the coefficient-two case 7m−8n−3 must be a nonzero multiple of 3,238,490,244,439,584. It gives the unique signed Jacobian class modulo 216 and a nonzero elliptic pairing, and constructs a locally soluble coefficient-six four-cover. There are 37 checked Lean research files. The original conjecture and five full coefficient cases remain open; no original-solution submission or acceptance.'
t=(OUT/'README.md').read_text().replace('The eighteen archives','The nineteen archives').replace('retains 35 kernel-checked','retains 37 kernel-checked')
a=t.index('## Current proof obligations');b=t.index('## Checked results retained');put(OUT/'README.md',t[:a]+'## Current proof obligations\n\n'+statement+'\n\n'+t[b:])
for n,app in [('descent/README.md','[Checkpoint 21](CHECKPOINT_TWENTY_ONE_REVIEW.md).'),('reproduction/README.md','The nineteenth archive, '+arc.name+', contains the signed modulo-216 and original-center computations, three independent nonzero pairing presentations, the joint norm calculation and the coefficient-six four-cover with their receipts. See CHECKPOINT_TWENTY_ONE_MANIFEST.json.')]:
 with (OUT/n).open('a') as f:f.write('\n## Checkpoint 21\n\n'+app+'\n')
for n,title in [('checkpoint21-LANE.md','w12 — JSP-000550'),('checkpoint21-index.md','JSP-000550 / Erdős 677')]:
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
entry(R/'checkpoint21-LANE.md','research/math-fleet/workers/w12/LANE.md');entry(R/'checkpoint21-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint21-entries.json';put(target,json.dumps(entries,ensure_ascii=False));meta=dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,archive_sha256=sha(arc),entries_chars=len(target.read_text()),entries_sha256=sha(target),replays=len(receipts),original_solved=False)
dump(R/'checkpoint21-entry-meta.json',meta);print(json.dumps(meta,indent=2))
