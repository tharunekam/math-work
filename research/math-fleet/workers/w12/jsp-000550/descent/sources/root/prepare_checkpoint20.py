#!/usr/bin/env python3
"""Build the research snapshot from completed verifications only."""
from pathlib import Path
from datetime import datetime,timezone
import base64,gzip,hashlib,io,json,shutil,tarfile
R=Path(__file__).resolve().parents[1];OLD=R/'checkpoint-19';OUT=R/'checkpoint-20';WORK=R/'checkpoint20-reproduction'
PARENT='df5676830a07259f76084bc1c2fbbdc1cf68add1';PREFIX='research/math-fleet/workers/w12/jsp-000550/'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def dump(p,v):put(p,json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def cp(p,q):q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
selected=set();base=R/'root';rep=base/'checkpoint20-replay'
receipts=sorted(rep.glob('*.receipt.json'))
for p in receipts:
 v=json.loads(p.read_text());assert v['returncode']==0 and v['stderr_empty'] and not v['original_solved']
 for n,h in v['source_sha256'].items():assert sha(R/n)==h,n;selected.add(R/n)
 assert sha(rep/(v['mode']+'.stdout'))==v['stdout_sha256'] and (rep/(v['mode']+'.stderr')).read_bytes()==b''
selected.update(p for p in rep.iterdir() if p.is_file())

tasks=json.loads((base/'checkpoint20-tasks.json').read_text())
assert {p.name.removesuffix('.receipt.json') for p in receipts}==set(tasks)
for n in ['prepare_checkpoint20.py','replay_checkpoint20.py','checkpoint20-tasks.json','replay_ratio2.py','checkpoint19-publication.json','checkpoint20-disk-receipt.json','CHECKPOINT_TWENTY_REVIEW.md','PRIZE_STATUS.md','magma-brave/nonmatching-2277420.txt']:selected.add(base/n)
selected.add(R/'general/ratio2/nonmatching/conic_sum_2277420.m')
src=base/'lean/Overlap72.lean';lg=src.with_suffix('.lean.log');rc=src.with_suffix('.lean.receipt.json');rr=json.loads(rc.read_text());assert rr['exit_code']==0 and rr['source_sha256_before']==rr['source_sha256_after']==sha(src) and 'error:' not in lg.read_text() and 'sorryAx' not in lg.read_text()
selected.update([src,lg,rc,base/'lean/make_overlap72.py',base/'root7-orientation/independent72.json',base/'root7-orientation/prime829.json'])
for f in selected:assert f.is_file() and f.resolve().is_relative_to(R)
for d in [OUT,WORK]:
 if d.exists():shutil.rmtree(d)
shutil.copytree(OLD,OUT)
for p in sorted(selected):cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
cp(src,OUT/'lean'/src.name);cp(lg,OUT/'receipts'/lg.name);cp(rc,OUT/'receipts/Overlap72.lean.json')
for p,fn in [(base/'CHECKPOINT_TWENTY_REVIEW.md','descent/CHECKPOINT_TWENTY_REVIEW.md'),(R/'search2/ratio2-strict-global/STRICT_CLASS_BOUND.md','ratio-two/STRICT_CLASS_BOUND.md'),(R/'search2/ratio2-conductor-floor/CONDUCTOR_FLOOR.md','ratio-two/CONDUCTOR_FLOOR.md'),(R/'c/ratio6/matching/MATCHING_SELMER.md','ratio-six/MATCHING_SELMER.md')]:cp(p,OUT/fn)
members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/CHECKPOINT_TWENTY_MANIFEST.json',members);buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tar:
 for row in members:
  data=(WORK/row['path']).read_bytes();t=tarfile.TarInfo(row['path']);t.size=len(data);t.mode=0o644;t.mtime=0;tar.addfile(t,io.BytesIO(data))
arc=OUT/'reproduction/strict-characters-and-matching-covers.tar.gz';arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))

s=json.loads((OLD/'status.json').read_text());s.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat());s['kernel_checked_research_files'].append('lean/Overlap72.lean')
s['checkpoint_twenty']=dict(review='descent/CHECKPOINT_TWENTY_REVIEW.md',coefficient_two_unconditional_Selmer_dimension='8+c',unconditional_c_upper=130,conditional_c_assuming_RH_for_strict_characters=0,conditional_both_Selmer_dimensions=8,zero_region_if_nontrivial_character=dict(real_part_greater_than='0.50001',absolute_imaginary_greater_than='1/8',absolute_imaginary_less_than=64),zero_region_cleared=False,principal_relations=1426,rational_primes_labelled=584,test_function_primes=9476,negative_zero_sum_margin_lower='0.463200248476323760489127',degree_720_infinite_ordinary_tower_if_c_at_least=3,strict_Artin_conductor_floor_is_absolute_F36_discriminant=True,coefficient_six_matching_S_unit_columns=36,coefficient_six_norm_kernel_columns=29,coefficient_six_measured_dimensions_E0_E3=7,coefficient_six_measured_dimensions_E40_E43=6,coefficient_six_measured_intersection=4,full_elliptic_ranks_known=False,arithmetic_replays=sorted(tasks))
s['checkpoint_twenty_reproduction_archive']=dict(file=str(arc.relative_to(OUT)),sha256=sha(arc),members=len(members),manifest='reproduction/CHECKPOINT_TWENTY_MANIFEST.json')
s['remaining_gap']='Original conjecture and five length-five ratios remain open. Coefficient-two two-Selmer dimensions both equal 8+c, conditionally eight; c unconditionally bounded but not determined. Coefficient-six new partners do not give full ranks. No original-solution PR.'
assert len(s['kernel_checked_research_files'])==35 and not s['original_problem_solved'] and not s['complete_lean_solution'] and s['justin_submission'] is None and s['upstream_merge'] is None
dump(OUT/'status.json',s)
statement='[Checkpoint twenty](descent/CHECKPOINT_TWENTY_REVIEW.md) bounds the common strict dimension c by 130 unconditionally and shows that any nonzero strict character forces a nonreal off-critical zero in a finite rectangle. Under the Riemann hypothesis for those characters both coefficient-two Selmer dimensions are eight. The coefficient-six measured matching dimensions have risen to seven and six. There are 35 checked Lean research sources. The original conjecture and five full coefficient cases remain open; no original-solution submission or acceptance.'
t=(OUT/'README.md').read_text().replace('The seventeen archives','The eighteen archives').replace('retains 34 kernel-checked','retains 35 kernel-checked')
a=t.index('## Current proof obligations');b=t.index('## Checked results retained');put(OUT/'README.md',t[:a]+'## Current proof obligations\n\n'+statement+'\n\n'+t[b:])
for n,app in [('descent/README.md','[Checkpoint twenty](CHECKPOINT_TWENTY_REVIEW.md).'),('reproduction/README.md','The eighteenth archive, '+arc.name+', contains the strict-character explicit formula, unconditional bounds, Artin conductor and full finite matching calculations with their receipts. See CHECKPOINT_TWENTY_MANIFEST.json.')]:
 with (OUT/n).open('a') as f:f.write('\n## Checkpoint twenty\n\n'+app+'\n')
for n,title in [('checkpoint20-LANE.md','w12 — JSP-000550'),('checkpoint20-index.md','JSP-000550 / Erdős 677')]:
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
entry(R/'checkpoint20-LANE.md','research/math-fleet/workers/w12/LANE.md');entry(R/'checkpoint20-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint20-entries.json';put(target,json.dumps(entries,ensure_ascii=False));meta=dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,archive_sha256=sha(arc),entries_chars=len(target.read_text()),entries_sha256=sha(target),replays=len(receipts),original_solved=False)
dump(R/'checkpoint20-entry-meta.json',meta);print(json.dumps(meta,indent=2))
