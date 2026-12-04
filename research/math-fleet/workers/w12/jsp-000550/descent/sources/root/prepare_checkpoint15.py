#!/usr/bin/env python3
"""Freeze the continuation proofs and actual checker receipts on top of C14."""
from pathlib import Path
from datetime import datetime, timezone
import base64,gzip,hashlib,io,json,shutil,tarfile

R=Path(__file__).resolve().parents[1];OLD=R/'checkpoint-14';OUT=R/'checkpoint-15';WORK=R/'checkpoint15-reproduction'
PARENT='0a9c3a0cac2abcecba1231c4525b2272e81c27d0';PREFIX='research/math-fleet/workers/w12/jsp-000550/'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def dump(p,x):put(p,json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def cp(p,q):q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
groups=['general/ratio2/matching-points/SMALL_MODELS_SHA256SUMS','general/ratio2/matching-points/SEARCH_CURVE_SHA256SUMS',
 'search2/k5-projected-lines/LINES_SHA256SUMS','c/ratio6/ct-conics/oriented/ORIENTED_SHA256SUMS','c/ratio6/ct-conics/direct-pair/DIRECT_SHA256SUMS','general/ratio2/matching-points/INTEGRAL_QUARTICS_SHA256SUMS']
selected=set();verified=[];visited=set()
def visit(p):
 p=p.resolve()
 if p in visited:return
 visited.add(p);selected.add(p);rows=[]
 for line in p.read_text().splitlines():
  h,n=line.split(maxsplit=1);f=(p.parent/n).resolve();assert f.is_relative_to(R) and sha(f)==h,(p,n)
  selected.add(f);rows.append(dict(path=str(f.relative_to(R)),sha256=h))
  if f.name.endswith(('SHA256SUMS','.sha256')):visit(f)
 verified.append(dict(manifest=str(p.relative_to(R)),sha256=sha(p),verified_members=rows))
for g in groups:visit(R/g)
for name in ['COMPACT_AND_PROJECTED_REVIEW.md','ORIENTED_AND_SEARCH_REVIEW.md','CHECKPOINT_FIFTEEN_REVIEW.md',
 'verify_direct_serialization.py','lean-projection-replay/DoubleProjection.prerequisites.json','priority-check-c15.json','checkpoint14-publication.json','replay_checkpoint15.py','replay_ratio2.py','prepare_checkpoint15.py']:
 selected.add(R/'root'/name)
replays=sorted((R/'root/checkpoint15-replay').glob('*.receipt.json'));assert len(replays)==6
for p in replays:
 v=json.loads(p.read_text());assert v['returncode']==0 and v['stderr_empty']
 for n,h in v['source_sha256'].items():
  assert sha(R/n)==h,n;selected.add(R/n)
 assert sha(p.with_name(p.name.replace('.receipt.json','.stdout')))==v['stdout_sha256']
 assert sha(p.with_name(p.name.replace('.receipt.json','.stderr')))==v['stderr_sha256']
selected.update(p for p in (R/'root/checkpoint15-replay').iterdir() if p.is_file())
mag=R/'root/magma-brave/checkpoint15-receipt.json';selected.add(mag);magma=json.loads(mag.read_text())
for row in magma['rows']:
 for k in ['input','output']:
  p=R/row[k];assert sha(p)==row[k+'_sha256'];selected.add(p)

lean=[]
for location,name in [('root/lean','ExactPairingJacobi'),('root/lean-projection-replay','DoubleProjection')]:
 p=R/location/(name+'.lean');log=p.with_suffix('.lean.log');rec=p.with_suffix('.lean.receipt.json')
 selected.add(p)
 if log.exists():selected.add(log)
 if rec.exists():selected.add(rec)
 if not rec.exists():continue
 rr=json.loads(rec.read_text())
 if rr['exit_code']!=0:continue
 assert rr['source_sha256_before']==rr['source_sha256_after']==sha(p)
 assert 'sorryAx' not in log.read_text() and 'error:' not in log.read_text()
 lean.append((name,p,log,rec))
selected.add(R/'root/lean/make_pairing_jacobi.py')
for d in [OUT,WORK]:
 if d.exists():shutil.rmtree(d)
shutil.copytree(OLD,OUT)
for p in sorted(selected):cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
for name,p,log,rec in lean:
 cp(p,OUT/'lean'/p.name);cp(log,OUT/'receipts'/(name+'.lean.log'));cp(rec,OUT/'receipts'/(name+'.lean.json'))
dump(OUT/'descent/CHECKPOINT_FIFTEEN_VERIFIED_MANIFESTS.json',verified)
cp(R/'root/CHECKPOINT_FIFTEEN_REVIEW.md',OUT/'descent/CHECKPOINT_FIFTEEN_REVIEW.md')
cp(R/'root/COMPACT_AND_PROJECTED_REVIEW.md',OUT/'descent/COMPACT_AND_PROJECTED_REVIEW.md')
cp(R/'root/ORIENTED_AND_SEARCH_REVIEW.md',OUT/'descent/ORIENTED_AND_SEARCH_REVIEW.md')
members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/CHECKPOINT_FIFTEEN_MANIFEST.json',members);buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tar:
 for row in members:
  b=(WORK/row['path']).read_bytes();t=tarfile.TarInfo(row['path']);t.size=len(b);t.mode=0o644;t.mtime=0;tar.addfile(t,io.BytesIO(b))
arc=OUT/'reproduction/compact-covers-and-oriented-norms.tar.gz';arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))
s=json.loads((OUT/'status.json').read_text());s.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat())
for name,_,_,_ in lean:s['kernel_checked_research_files'].append('lean/'+name+'.lean')
s['checkpoint_fifteen_lean_results']={x:('kernel-checked' if x in [n for n,*_ in lean] else 'source only; no successful checker receipt') for x in ['ExactPairingJacobi','DoubleProjection']}
s['ratio_two_reduction']['compact_search_models']=dict(masks=[8404992,10649644,2277420],invertible_exact_models=3,quartic_coefficients=15,numerator_digits=[15,19,14],
 elliptic_model_coefficient_heights=[1,1,1,195,4303],known_point_control_masks=[9003468,7094692,15016040],new_independent_points=0,full_rank_upper_bound_changed=False,integral_basis_heights=[6823,14188,10444],
 root_replayed=True,proof='descent/COMPACT_AND_PROJECTED_REVIEW.md',curve_review='descent/ORIENTED_AND_SEARCH_REVIEW.md')
s['ratio_six_reduction']['oriented_norm_reduction']=dict(class_mask=308,first_target_absolute_norm=1863233581221687,oriented_large_prime=621077860407229,
 new_odd_valuation_ideal_support_rational_bases=[2,3,37,47,107,173,293,8431,17977],new_odd_valuation_places=11,maximum_ideal_norm=17977,
 exact_reciprocal_factors=14,relative_discriminant_norms=[576,1152,1296,2889,7056,36864,46953,97569,577536,880873,921744,3566313,33554432,37748736],
 product_and_square_correction_checked=True,local_solubility_all_factors=True,all_reciprocal_coordinates_supplied=False,
 intended_h40_pairing_value=None,root_replayed=True,proof='descent/ORIENTED_AND_SEARCH_REVIEW.md')
s['k5_projected_prime_sites']=dict(prerequisite='Retained exact denominator exclusion q<=10^2000 and all25 original owner packets >10^167',
 included_models=108,jet_identities=264,site_excess_lower_bound='10^139',coefficients_2_and_6=dict(distinct_excess_sites=16,
 minimum_choices_absent_from_original_lcm=10,minimum_distinct_bases_in_projected_union=41),original_contradiction=False,root_symbolic_review=True,
 root_replayed=True,proof='descent/COMPACT_AND_PROJECTED_REVIEW.md')
s['ratio_six_reduction']['direct_pair_inputs']=dict(first_mask=304,second_label='h40 on E43',ten_serialized_coefficients_checked=True,degree_15_field_matched=True,actual_pairing_bit=None)
s['brave_magma_checkpoint15']=dict(rows=magma['rows'],intended_pairing_value=None)
s['remaining_gap']='Original open. Five full length-five ratios and arbitrary lengths remain unresolved. Coefficient2 has exact compact covers and three known-subgroup search controls but no missing independent point or unrestricted rank upper bound. Coefficient6 has two exact norm substitutions and fourteen locally soluble reciprocal equations but no complete set of witnesses or intended pairing value. Projected-prime restrictions do not contradict original equality.'
s['checkpoint_fifteen_reproduction_archive']=dict(file=str(arc.relative_to(OUT)),sha256=sha(arc),members=len(members),manifest='reproduction/CHECKPOINT_FIFTEEN_MANIFEST.json')
assert len(s['kernel_checked_research_files'])==28+len(lean) and len(s['complete_coefficient_cases'])==2
assert not s['original_problem_solved'] and not s['complete_lean_solution'] and not s['ratio_two_reduction']['ratio_solved'] and not s['ratio_six_reduction']['ratio_solved']
assert s['justin_submission'] is None and s['upstream_merge'] is None
dump(OUT/'status.json',s)
readme=(OUT/'README.md').read_text();start=readme.index('## Current proof obligations');end=readme.index('## Checked results retained')
summary='''[Checkpoint fifteen](descent/CHECKPOINT_FIFTEEN_REVIEW.md) supplies three
compact coefficient-two quartics, a small elliptic search model and three
exact positive search controls. All three points belong to the known
subgroup. The unrestricted rank upper bound and missing points remain open.

Two explicit coefficient-six norm changes reduce the missing conic point
to fourteen locally soluble reciprocal factors, with a complete exact
formula recovering the original coordinates from witnesses. The witnesses
are not all known, and the intended pairing is unresolved. At length five,
108 projected-site certificates imply large excess prime contributions
without an original contradiction. The preceding complete matching pairing
is zero. The complete coefficients 4/3 and 3 and prior root exclusions
remain intact. Five full length-five cases and arbitrary lengths are open.
'''
names=', '.join(x[0] for x in lean) or 'none in this checkpoint'
leanline=f'Kernel-checked research files: {len(s["kernel_checked_research_files"])}. New successfully checked files: {names}. No complete Justin submission, acceptance, award or original-solution merge.\n'
readme=readme.replace('The packet retains 27 kernel-checked Lean sources.','The packet retains 30 kernel-checked Lean sources.').replace('The five archives in','The thirteen archives in').replace('The next active coefficient is4; ratio 2 continues in a separate arithmetic subtask.','The current separate arithmetic tasks address coefficients 2 and 6 and the degree-36 certification gap.')
end=readme.index('## Checked results retained')
put(OUT/'README.md',readme[:start]+'## Current proof obligations\n\n'+summary+'\n'+leanline+'\n'+readme[end:])
with (OUT/'descent/README.md').open('a') as f:f.write('\n## Checkpoint fifteen\n\n[Reviewed checkpoint](CHECKPOINT_FIFTEEN_REVIEW.md), [compact covers and projections](COMPACT_AND_PROJECTED_REVIEW.md), and [oriented norm and point controls](ORIENTED_AND_SEARCH_REVIEW.md).\n')
with (OUT/'reproduction/README.md').open('a') as f:f.write('\n## Checkpoint fifteen\n\nExtract `compact-covers-and-oriented-norms.tar.gz` after the preceding twelve archives. `CHECKPOINT_FIFTEEN_MANIFEST.json` lists all members. Six actual root CAS/Python replays, exact mathematical reviews, and two successful Lean receipts are preserved. The direct pair and reciprocal Magma timeouts are recorded as a failed discovery attempt.\n')
for rootname,title in [('checkpoint15-LANE.md','w12 - JSP-000550 / Erdos677'),('checkpoint15-index.md','JSP-000550 / Erdos677')]:
 put(R/rootname,'# '+title+'\n\nBranch: `research/math-fleet/w12-justin-20261204`; [claim59](https://github.com/tharunekam/math-work/issues/59). Operations key `justin-sun:jsp-000550`, run `w12-justin-20261204`, generation1.\n\nCheckpoint fifteen: exact compact coefficient-two models and three known point controls, two oriented coefficient-six norm substitutions and fourteen reciprocal factors, and large projected prime excesses at length five. The original remains open; no complete prize submission or original-solution merge.\n\n'+leanline+'\nPacket: `research/math-fleet/workers/w12/jsp-000550/README.md`. Read the latest issue, status and operations lease before continuing. Current distinct assignments: coefficient-two global points; degree36 global-Selmer certification; coefficient-six explicit coordinates or equivalent pairing.\n')
files=[p for p in sorted(OUT.rglob('*')) if p.is_file() and p.name!='MANIFEST.json']
dump(OUT/'MANIFEST.json',[dict(path=str(p.relative_to(OUT)),sha256=sha(p),bytes=p.stat().st_size) for p in files])
entries=[]
def entry(p,target):
 b=p.read_bytes();binary=p.suffix=='.gz'
 if not binary:assert not any(c<32 and c not in (9,10,13) for c in b),p
 entries.append(dict(path=target,mode='100644',type='blob',expected_git_blob_sha=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
  encoding='base64' if binary else 'utf-8',content=base64.b64encode(b).decode() if binary else p.read_text()))
for p in sorted(OUT.rglob('*')):
 if p.is_file() and (not (OLD/p.relative_to(OUT)).exists() or p.read_bytes()!=(OLD/p.relative_to(OUT)).read_bytes()):entry(p,PREFIX+str(p.relative_to(OUT)))
entry(R/'checkpoint15-LANE.md','research/math-fleet/workers/w12/LANE.md');entry(R/'checkpoint15-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint15-entries.json';put(target,json.dumps(entries,ensure_ascii=False))
meta=dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,archive_sha256=sha(arc),
 entries_chars=len(target.read_text()),entries_sha256=sha(target),lean_checked=[n for n,*_ in lean],original_solved=False)
dump(R/'checkpoint15-entry-meta.json',meta);print(json.dumps(meta,indent=2))
