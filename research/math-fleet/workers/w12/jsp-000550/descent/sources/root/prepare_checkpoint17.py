#!/usr/bin/env python3
"""Build the research snapshot from completed verifications only."""
from pathlib import Path
from datetime import datetime,timezone
import base64,gzip,hashlib,io,json,shutil,tarfile
R=Path(__file__).resolve().parents[1];OLD=R/'checkpoint-16';OUT=R/'checkpoint-17';WORK=R/'checkpoint17-reproduction'
PARENT='91670bb7b0f5eda4b7b19ab2759b6d5d372bcded';PREFIX='research/math-fleet/workers/w12/jsp-000550/'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def dump(p,v):put(p,json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def cp(p,q):q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
selected=set();base=R/'root';rep=base/'checkpoint17-replay'
receipts=sorted(rep.glob('*.receipt.json'))
for p in receipts:
 v=json.loads(p.read_text());assert v['returncode']==0 and v['stderr_empty'] and not v['original_solved']
 for n,h in v['source_sha256'].items():assert sha(R/n)==h,n;selected.add(R/n)
 assert sha(rep/(v['mode']+'.stdout'))==v['stdout_sha256'] and (rep/(v['mode']+'.stderr')).read_bytes()==b''
selected.update(p for p in rep.iterdir() if p.is_file())

tasks=json.loads((base/'checkpoint17-tasks.json').read_text())
assert {p.name.removesuffix('.receipt.json') for p in receipts}==set(tasks)
for n in ['prepare_checkpoint17.py','replay_checkpoint17.py','checkpoint17-tasks.json','replay_transfer_coordinates.py','replay_ratio2.py','checkpoint16-publication.json','checkpoint17-disk-receipt.json','REVERSED_NORM_REVIEW.md','CHECKPOINT_SEVENTEEN_REVIEW.md','magma-brave/make_checkpoint17_receipt.py','magma-brave/three_integral_input.py','PRIZE_STATUS.md']:selected.add(base/n)
for n in ['c/ratio6/ct-conics/oriented/primitive/check_input.py','general/ratio2/field36-work/PROJECTOR.md','general/ratio2/field36-work/unitrank.txt']:selected.add(R/n)
mag=base/'magma-brave/checkpoint17-receipt.json';selected.add(mag);magma=json.loads(mag.read_text())
for row in magma['rows']:
 for k in ['input','output']:
  p=R/row[k];assert sha(p)==row[k+'_sha256'];selected.add(p)

src=base/'lean/PrincipalMinorIndex.lean';lg=src.with_suffix('.lean.log');rc=src.with_suffix('.lean.receipt.json');rr=json.loads(rc.read_text())
assert rr['exit_code']==0 and rr['source_sha256_before']==rr['source_sha256_after']==sha(src) and 'sorryAx' not in lg.read_text() and 'error:' not in lg.read_text()
selected.update([src,lg,rc])
for n in ['checkpoint17-extra.json','checkpoint17-results.json']:
 q=base/n
 if q.exists():
  selected.add(q)
  if n=='checkpoint17-extra.json':
   for rel,h in json.loads(q.read_text()).items():assert sha(R/rel)==h;selected.add(R/rel)
for f in selected:assert f.is_file() and f.resolve().is_relative_to(R)
for d in [OUT,WORK]:
 if d.exists():shutil.rmtree(d)
shutil.copytree(OLD,OUT)
for p in sorted(selected):cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
cp(src,OUT/'lean'/src.name);cp(lg,OUT/'receipts'/lg.name);cp(rc,OUT/'receipts/PrincipalMinorIndex.lean.json')

for n,fn in [('CHECKPOINT_SEVENTEEN_REVIEW.md','descent/CHECKPOINT_SEVENTEEN_REVIEW.md'),('exact-s-units/EXACT_UNITS.md','ratio-two/EXACT_PROJECTED_S_UNITS.md'),('exact-s-units/PRINCIPAL_IDEALS.md','ratio-two/PRINCIPAL_IDEALS.md'),('good-prime-transfer/GOOD_PRIME_TRANSFER.md','ratio-two/GOOD_PRIME_TRANSFER.md'),('REVERSED_NORM_REVIEW.md','ratio-six/TWO_NORM_EQUATIONS.md')]:
 cp(base/n,OUT/fn)
members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/CHECKPOINT_SEVENTEEN_MANIFEST.json',members);buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tar:
 for row in members:
  data=(WORK/row['path']).read_bytes();t=tarfile.TarInfo(row['path']);t.size=len(data);t.mode=0o644;t.mtime=0;tar.addfile(t,io.BytesIO(data))
arc=OUT/'reproduction/units-transfer-and-conics.tar.gz';arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))

s=json.loads((OLD/'status.json').read_text());s.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat());s['kernel_checked_research_files'].append('lean/PrincipalMinorIndex.lean')
s['checkpoint_seventeen']=dict(review='descent/CHECKPOINT_SEVENTEEN_REVIEW.md',projected_S_unit_dimension=19,certified_independent_projected_S_units=19,explicit_signed_unit_exponent_products=19,nonS_valuations_certified_zero=10849,maximum_exponent=3054,finite_divisor_matrix=[571,589],independent_rows=570,principal_divisor_lattice_index=1,individual_ideals_principal_mod_S=569,remaining_two_product_principal_mod_S=True,full_nonS_class_group_proved_odd=False,transferred_degree45_images=589,all_rational_primes_labelled=306,good_primes_strict_dimension_reduced=305,good_primes_strict_component_forced_zero=34,alternate_quartics_with_explicit_generic_inverse=3,small_alternate_heights=[2362,4008],reciprocal_norm_equations_remaining=2,reciprocal_discriminant_norms=[262144,32768],primitive_ternary_discriminant=1,primitive_ternary_original_norm_witness=False,intended_CTP_value=None,arithmetic_replays=sorted(tasks),public_magma_runs=magma['rows'])
q=base/'checkpoint17-results.json'
if q.exists():s['checkpoint_seventeen'].update(json.loads(q.read_text()))
s['checkpoint_seventeen_reproduction_archive']=dict(file=str(arc.relative_to(OUT)),sha256=sha(arc),members=len(members),manifest='reproduction/CHECKPOINT_SEVENTEEN_MANIFEST.json')
s['remaining_gap']='Original conjecture and five length-five ratios remain open. Coefficient two: full projected S-unit basis supplied, unknown projected S-class group and unresolved global points remain. Coefficient six: two reciprocal norm equations or a small primitive ternary conic, but no final coordinates or pairing. No full solution PR.'
assert len(s['kernel_checked_research_files'])==32 and not s['original_problem_solved'] and not s['complete_lean_solution'] and s['justin_submission'] is None and s['upstream_merge'] is None
dump(OUT/'status.json',s)
statement='[Checkpoint seventeen](descent/CHECKPOINT_SEVENTEEN_REVIEW.md) supplies all 19 projected S-unit basis classes in the degree-36 descent, an exact index-one ideal relation lattice, transfer of 589 elements, and the local vanishing of the unknown strict component at 34 good primes. Three explicit alternate genus-one models and two reduced norm equations are verified. There are 32 kernel-checked Lean research sources. The original prize conjecture and five full length-five ratios remain open; no original-solution PR, acceptance or upstream merge.'
t=(OUT/'README.md').read_text().replace('retains 31 kernel-checked','retains 32 kernel-checked').replace('The fourteen archives','The fifteen archives')
a=t.index('## Current proof obligations');b=t.index('## Checked results retained');put(OUT/'README.md',t[:a]+'## Current proof obligations\n\n'+statement+'\n\n'+t[b:])
for n,app in [('descent/README.md','[Checkpoint seventeen](CHECKPOINT_SEVENTEEN_REVIEW.md).'),('reproduction/README.md','The fifteenth archive, '+arc.name+', contains the signed S-unit products, checked ideal matrix, norm images and exact conic models. See CHECKPOINT_SEVENTEEN_MANIFEST.json.')]:
 with (OUT/n).open('a') as f:f.write('\n## Checkpoint seventeen\n\n'+app+'\n')
for n,title in [('checkpoint17-LANE.md','w12 — JSP-000550'),('checkpoint17-index.md','JSP-000550 / Erdős 677')]:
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
entry(R/'checkpoint17-LANE.md','research/math-fleet/workers/w12/LANE.md');entry(R/'checkpoint17-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint17-entries.json';put(target,json.dumps(entries,ensure_ascii=False));meta=dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,archive_sha256=sha(arc),entries_chars=len(target.read_text()),entries_sha256=sha(target),replays=len(receipts),original_solved=False)
dump(R/'checkpoint17-entry-meta.json',meta);print(json.dumps(meta,indent=2))
