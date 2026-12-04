#!/usr/bin/env python3
"""Freeze the complete matching pairing and the next exact descent certificates."""
from pathlib import Path
from datetime import datetime, timezone
import base64, gzip, hashlib, io, json, shutil, tarfile

R=Path(__file__).resolve().parents[1]
OLD=R/'checkpoint-13'; OUT=R/'checkpoint-14'; WORK=R/'checkpoint14-reproduction'
PREFIX='research/math-fleet/workers/w12/jsp-000550/'
PARENT='3114a74437b73f5b551118382e9f7ba80d89eaa4'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s): p.parent.mkdir(parents=True,exist_ok=True); p.write_text(s)
def dump(p,x): put(p,json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def cp(p,q): q.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(p,q)

groups=[
 'general/ratio2/matching-pairing/verified/FISHER_GLOBAL_SHA256SUMS',
 'general/ratio2/matching-pairing/fisher-local/FISHER_LOCAL_SHA256SUMS',
 'root/jacobi-review/JACOBI_SHA256SUMS',
 'search2/jacobi-sign-review/JACOBI_SHA256SUMS',
 'search2/original-projected-lcms/PROJECTED_SHA256SUMS',
 'c/ratio6/ct-conics/SECOND_REDUCTION_SHA256SUMS',
 'c/ratio6/ct-conics/PAIRING_CONTROL_SHA256SUMS',
]
selected=set(); verified=[]; visited=set()
def include_manifest(p):
 p=p.resolve()
 if p in visited: return
 visited.add(p); selected.add(p); rows=[]
 for line in p.read_text().splitlines():
  h,rel=line.split(maxsplit=1); f=(p.parent/rel).resolve()
  assert f.is_relative_to(R.resolve()) and sha(f)==h,(p,rel)
  selected.add(f); rows.append(dict(path=str(f.relative_to(R)),sha256=h))
  if f.name.endswith(('.sha256','SHA256SUMS')): include_manifest(f)
 verified.append(dict(manifest=str(p.relative_to(R)),sha256=sha(p),verified_members=rows))
for n in groups: include_manifest(R/n)
for n in ['CHECKPOINT_FOURTEEN_REVIEW.md','FISHER_PAIRING_REVIEW.md',
 'PROJECTED_LCMS_REVIEW.md','SECOND_SIX_REDUCTION_REVIEW.md',
 'replay_checkpoint14.py','replay_fisher_local.py','replay_ratio2.py',
 'replay_jacobi_controls.py','fisher_real_sturm.gp','checkpoint13-publication.json',
 'committed-duplicate-cleanup-c13.json','prepare_checkpoint14.py']:
 selected.add(R/'root'/n)
replays=sorted((R/'root/checkpoint14-replay').glob('*.receipt.json'))
assert len(replays)==7,len(replays)
for p in replays:
 a=json.loads(p.read_text()); assert a['returncode']==0 and a['stderr_empty']
 assert all(sha(R/n)==h for n,h in a['source_sha256'].items()),p
 assert sha(p.with_name(p.name.replace('.receipt.json','.stdout')))==a['stdout_sha256']
 assert sha(p.with_name(p.name.replace('.receipt.json','.stderr')))==a['stderr_sha256']
selected.update(p for p in (R/'root/checkpoint14-replay').iterdir() if p.is_file())
a=json.loads((R/'root/jacobi-review/actual.receipt.json').read_text())
assert a['returncode']==0 and a['stderr_empty']
assert all(sha(R/'root/jacobi-review'/n)==h for n,h in a['source_sha256'].items())
magma=json.loads((R/'root/magma-brave/checkpoint14-receipt.json').read_text())
selected.add(R/'root/magma-brave/checkpoint14-receipt.json')
for row in magma['rows']:
 for key in ['input','output']:
  p=R/row[key];assert sha(p)==row[key+'_sha256'];selected.add(p)

for p in [OUT,WORK]:
 if p.exists(): shutil.rmtree(p)
shutil.copytree(OLD,OUT)
for p in sorted(selected): cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
dump(OUT/'descent/CHECKPOINT_FOURTEEN_VERIFIED_MANIFESTS.json',verified)
put(OUT/'descent/CHECKPOINT_FOURTEEN_REVIEW.md',(R/'root/CHECKPOINT_FOURTEEN_REVIEW.md').read_text())
put(OUT/'ratio-two/COMPLETE_MATCHING_PAIRING.md','''# Exact matching Cassels--Tate pairing: zero

The original matching classes8404992,10649644,2277420 have exact
compatible quartic covers. The full Fisher global data and every local
contribution have now been independently reconstructed and checked.
The good finite places contribute-1, the22 exceptional finite places
contribute+1 in total, and the real places contribute-1. The global
product is+1, equivalently zero in Q/Z.

The seven-dimensional constructed matching Selmer subspace is isotropic.
Its five known global classes pair trivially and the two remaining
quotient generators have this checked zero pairing. This does not give
an unrestricted Selmer bound, rank7, or any missing quartic point.
The full original coefficient-two case and arbitrary lengths remain open.

* [Independent mathematical review](../descent/sources/root/FISHER_PAIRING_REVIEW.md)
* [Global data](../descent/sources/general/ratio2/matching-pairing/verified/GLOBAL_FISHER.md)
* [Full local calculation](../descent/sources/general/ratio2/matching-pairing/fisher-local/PAIRING.md)
* [Actual root replay](../descent/sources/root/checkpoint14-replay/two-fisher-local.receipt.json)
* [Odd-group sign proof and independent controls](../descent/sources/root/jacobi-review/ODD_GROUP_SIGN.md)

The root separately checks the120-digit cyclic residue-ring Jacobi
symbol using integer arithmetic, real signs by exact Sturm intervals,
and the difficult dyadic norm hyperplane by13 independent explicit norms.
The frozen archive includes raw inputs, output, manifests and receipts.
This is an exact mathematical/CAS certificate, not end-to-end Lean.
''')
put(OUT/'ratio-six/SECOND_CONIC_AND_CONTROL.md','''# Soluble second conic and a complete known-zero control

Class308=c304+h40 is reduced exactly to X^2-A*Y^2=B over the degree15
field. The field norms are-2 and14177639161936963496220633. The global
Hilbert test proves that this conic is soluble. Coordinates have not
yet been found, so the intended pairing with h40 is still unknown.

Once the missing quartic and Fisher quadratic are available, the
pairing is the unramified character of one content ideal times four
local corrections above47. The finite-support proof and exact local
data are independently reviewed and replayed.

The same first quartic, character and exceptional places were also
tested end to end with zero as the second Selmer argument. Its exact
cubic square root, content-ideal HNF and four local evaluations give
the required sign+1. This control verifies the method on a known
answer; it does not determine the intended h40 pairing. A separate
exact HNF ideal relation checks the inert-character branch.

* [Independent review](../descent/sources/root/SECOND_SIX_REDUCTION_REVIEW.md)
* [Exact reduction](../descent/sources/c/ratio6/ct-conics/SECOND_REDUCTION.md)
* [Known-zero control](../descent/sources/c/ratio6/ct-conics/PAIRING_CONTROL.md)
* [Root reduction replay](../descent/sources/root/checkpoint14-replay/six-second-reduction.receipt.json)
* [Root control replay](../descent/sources/root/checkpoint14-replay/six-pairing-control.receipt.json)

The recorded Magma computation timed out without coordinates. That
attempt supplies no witness or pairing value. The complete earlier
rootclass40 exclusion is retained; classes0,3,43 remain unresolved.
''')
put(OUT/'all-length/PROJECTED_LCMS.md','''# Large excess parts in the projected LCMs

Let Delta=m-n and H=m+n+k+1. Take the LCMs L_D,L_H of the two blocks
Delta+s,H+t for |s|,|t|<k, and set G=gcd(L_D,L_H). Their gcd contains
the gcd of the original interval LCMs. Polynomial crossing identities
give an explicit coefficient-only bound on additional shared factors,
apart from at most floor((k+1)/2) classified exceptional linear terms.

If the original later LCM divides the earlier, k>=5 and
log m>120k^2 log(3k), both L_D/G and L_H/G exceed m^(k/10).
Each has more than k/11 distinct excess prime bases; the sets are
disjoint. Under primitive degree and a stronger height hypothesis,
the neighboring shifts satisfy further explicit bounds, with the
odd reflected resonance handled separately.

These necessary conditions show original divisibility does not
propagate to the two projected LCMs. They do not contradict original
equality. The25-cell CRT control has the correct periodic defect
ratio and shared-prime grid but unequal true original LCMs.

* [Mathematical proof](../descent/sources/search2/original-projected-lcms/PROJECTED_LCMS.md)
* [Neighboring-shift refinement](../descent/sources/search2/original-projected-lcms/NEIGHBORING_SEPARATIONS.md)
* [Independent proof review](../descent/sources/root/PROJECTED_LCMS_REVIEW.md)
* [Actual finite-control replay](../descent/sources/root/checkpoint14-replay/projected-lcms.receipt.json)

The unbounded conclusions use the reviewed proofs. Finite controls
check identities and implementation, not all possible counterexamples.
''')

members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/CHECKPOINT_FOURTEEN_MANIFEST.json',members)
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tf:
 for row in members:
  b=(WORK/row['path']).read_bytes();info=tarfile.TarInfo(row['path']);info.size=len(b);info.mode=0o644;info.mtime=0;tf.addfile(info,io.BytesIO(b))
arc=OUT/'reproduction/complete-pairing-and-second-conic.tar.gz'
arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))
status=json.loads((OUT/'status.json').read_text())
status.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat())
two=status['ratio_two_reduction']
two['exact_matching_quartics'].update(masks=[8404992,10649644,2277420],pairing_value_certified=True,
 proof='ratio-two/COMPLETE_MATCHING_PAIRING.md')
two['complete_matching_pairing']=dict(ordered_masks=[8404992,10649644,2277420],
 good_finite_product=-1,exceptional_finite_places=22,exceptional_finite_product=1,
 real_product=-1,total_product=1,value_in_Q_mod_Z=0,matching_subspace_dimension=7,
 matching_subspace_isotropic=True,known_global_radical_subspace_dimension=5,
 full_selmer_kernel_asserted=False,unrestricted_selmer_dimension_proved=False,
 full_rank_upper_bound_changed=False,rank_seven_proved=False,missing_global_points_found=False,
 good_place_coverage_proved=True,independent_cyclic_integer_Jacobi=True,
 exact_real_Sturm_certificates=True,independent_dyadic_norm_hyperplane=True,
 root_replayed=True,end_to_end_lean_checked=False,proof='ratio-two/COMPLETE_MATCHING_PAIRING.md')
two['remaining_obligation']='Class4 excluded. Class7 still needs a complete rational-direction classification or an adequate global rank certificate. The constructed matching Selmer space has dimension7 and zero restricted pairing. Search missing global points and independently close the degree36/global-Selmer gap; neither task is complete.'
six=status['ratio_six_reduction']
six['second_conic']=dict(class_mask=308,norm_A=-2,norm_B=14177639161936963496220633,
 exact_norm_equivalence=True,global_solubility_proved=True,explicit_coordinates_found=False,
 intended_pairing_value=None,finite_support_content_ideal_formula_proved=True,
 exceptional_inert_places=[{'p':47,'index':2,'f':1},{'p':47,'index':3,'f':1},{'p':47,'index':5,'f':3},{'p':47,'index':7,'f':3}],
 root_replayed=True,proof='ratio-six/SECOND_CONIC_AND_CONTROL.md')
six['same_first_quartic_known_zero_control']=dict(second_argument='zero Kummer class of 2H40',
 sign=1,relative_cubic_square_root_checked=True,content_ideal_exact_HNF=True,
 four_local_corrections_checked=True,inert_ideal_class_exact_HNF=True,
 intended_h40_pairing_computed=False,root_replayed=True,proof='ratio-six/SECOND_CONIC_AND_CONTROL.md')
six['remaining_obligation']='Find explicit coordinates on the proved-soluble class308 conic, or an equivalent exact cochain, then compute the intended c,h40 pairing. Complete the global direction/rank obligations for classes0,3,43. No intended pairing value or new original exclusion follows from the known-zero control.'
status['projected_lcm_separation']=dict(original_one_way_divisibility_required=True,k_minimum=5,
 height_hypothesis='log m>120*k^2*log(3*k)',
 projected_blocks='Delta+s,H+t for |s|,|t|<k; Delta=m-n,H=m+n+k+1',
 each_excess_part_lower_bound='m^(k/10)',each_excess_prime_count_lower_bound='k/11',
 exceptional_linear_factor_count_upper_bound='floor((k+1)/2)',
 independent_symbolic_review=True,actual_finite_controls_root_replayed=True,
 original_contradiction_proved=False,end_to_end_lean_checked=False,proof='all-length/PROJECTED_LCMS.md')
status['brave_magma_checkpoint14']=dict(rows=magma['rows'],norm_witness_returned=False,intended_pairing_value=None)
status['remaining_gap']='Original all-length conjecture open. Complete length-five coefficients4/3 and3 and root exclusions coefficient2/class4, coefficient6/class40 retained. Coefficient2 constructed matching pairing now proved zero, without a full rank bound or missing global points. Coefficient6 remaining conic proved soluble but explicit coordinates and intended pairing unknown. Projected-LCM constraints do not contradict an original collision. Five full coefficients and arbitrary lengths remain unresolved.'
status['active_research_subtasks']=['coefficient2 missing global points on exact compact covers',
 'coefficient2 degree36 S-class/global-Selmer certificate, independent of point search',
 'coefficient6 class308 explicit norm solution or equivalent exact pairing cochain']
status['checkpoint_fourteen_reproduction_archive']=dict(file=str(arc.relative_to(OUT)),sha256=sha(arc),
 manifest='reproduction/CHECKPOINT_FOURTEEN_MANIFEST.json',members=len(members))
assert len(status['kernel_checked_research_files'])==28 and len(status['complete_coefficient_cases'])==2
assert not status['original_problem_solved'] and not status['complete_lean_solution'] and not two['ratio_solved'] and not six['ratio_solved']
assert status['justin_submission'] is None and status['upstream_merge'] is None
dump(OUT/'status.json',status)

readme=(OUT/'README.md').read_text();start=readme.index('## Current proof obligations');end=readme.index('## Checked results retained')
readme=readme[:start]+'''## Current proof obligations

[Checkpoint fourteen](descent/CHECKPOINT_FOURTEEN_REVIEW.md) completes the
[coefficient-two matching pairing](ratio-two/COMPLETE_MATCHING_PAIRING.md):
its value is zero. The seven-dimensional constructed subspace is isotropic,
but the unrestricted Selmer computation, full rank bound and missing global
points remain unresolved. The exact full-place calculation is preserved.

The [coefficient-six next conic](ratio-six/SECOND_CONIC_AND_CONTROL.md)
is proved soluble. Coordinates and the intended pairing are outstanding.
Its content-ideal method passes an exact same-first-quartic known-zero
control. [Projected LCM separation](all-length/PROJECTED_LCMS.md) gives
new necessary conditions at large heights, without an original contradiction.

The complete coefficient cases4/3 and3, root exclusions coefficient2/class4
and coefficient6/class40, and all28 kernel-checked Lean research sources
are retained. Five full length-five coefficients and arbitrary lengths
remain unresolved. No complete original submission, organizer acceptance,
award or original-solution upstream merge is claimed.

'''+readme[end:];put(OUT/'README.md',readme)
for rel,title,target in [('descent/README.md','Checkpoint fourteen','CHECKPOINT_FOURTEEN_REVIEW.md'),
 ('ratio-two/README.md','Complete matching pairing','COMPLETE_MATCHING_PAIRING.md'),
 ('ratio-six/README.md','Second conic and known-zero control','SECOND_CONIC_AND_CONTROL.md')]:
 with (OUT/rel).open('a') as f:f.write('\n## '+title+'\n\n[Checkpoint fourteen]('+target+'). The original remains open.\n')
with (OUT/'reproduction/README.md').open('a') as f:f.write('''
## Checkpoint fourteen

Extract `complete-pairing-and-second-conic.tar.gz` after the preceding
eleven archives. `CHECKPOINT_FOURTEEN_MANIFEST.json` lists exact sources
and receipts. Python3 and PARI/GP2.17.2 reproduce the supplied arithmetic.
Seven root replay receipts cover the new results; the supplementary
odd-group sign proof has its own root run and independent controls.
The full pairing replay includes exact finite-place coverage, a separate
cyclic integer Jacobi check, rational real-sign certificates and a dyadic
norm-hyperplane check. The number-field work is not end-to-end Lean.

The coefficient-six norm timeout and known-zero control have their exact
scope recorded. Neither determines the still-unknown intended pairing.
The new projected-LCM theorems depend on the mathematical proof, not
on finite searches. The original problem remains open.
''')
put(R/'checkpoint14-LANE.md','''# w12 - JSP-000550 / Erdos677

Branch: `research/math-fleet/w12-justin-20261204`.
Claim: https://github.com/tharunekam/math-work/issues/59 .
Operations key: `justin-sun:jsp-000550`; run `w12-justin-20261204`, generation1.

Original open. Checkpoint fourteen saves the complete coefficient-two
matching Cassels--Tate pairing with value zero, the coefficient-six
soluble-conic reduction and known-zero control, and projected-LCM
separation theorems. Exact sources, proof reviews and seven root replay
receipts are preserved. All28 earlier Lean research files remain.
There is no complete Justin submission or original-solution upstream merge.

See `jsp-000550/descent/CHECKPOINT_FOURTEEN_REVIEW.md` and `status.json`.
General worker: coefficient2 missing global points; independent arithmetic
worker: coefficient2 degree36/global-Selmer certificate; coefficient worker:
coefficient6 exact norm coordinates or equivalent cochain. Root reviews,
replays and publishes. No second original is claimed. Continuation defers
to a live owner and renews this claim by exact CAS.
''')
put(R/'checkpoint14-index.md','''# JSP-000550 / Erdos677

w12 branch `research/math-fleet/w12-justin-20261204`, claim issue59.
Packet: `research/math-fleet/workers/w12/jsp-000550/README.md`.
Original open. Checkpoint fourteen completes the coefficient-two matching
pairing, proving it is zero, and saves the coefficient-six next soluble
conic, known-zero control and all-length projected-LCM separation.
Full rank and original-direction obligations remain unresolved. Complete
cases4/3 and3 and root exclusions coefficient2/class4, coefficient6/class40
are retained. No complete submission, acceptance, prize or upstream merge.
''')
files=[p for p in sorted(OUT.rglob('*')) if p.is_file() and p.name!='MANIFEST.json']
dump(OUT/'MANIFEST.json',[dict(path=str(p.relative_to(OUT)),sha256=sha(p),bytes=p.stat().st_size) for p in files])
entries=[]
def entry(p,target):
 b=p.read_bytes();binary=p.suffix=='.gz'
 if not binary: assert not any(c<32 and c not in (9,10,13) for c in b),str(p)
 entries.append(dict(path=target,mode='100644',type='blob',expected_git_blob_sha=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
  encoding='base64' if binary else 'utf-8',content=base64.b64encode(b).decode() if binary else p.read_text()))
for p in sorted(OUT.rglob('*')):
 if p.is_file() and (not (OLD/p.relative_to(OUT)).exists() or p.read_bytes()!=(OLD/p.relative_to(OUT)).read_bytes()):entry(p,PREFIX+str(p.relative_to(OUT)))
entry(R/'checkpoint14-LANE.md','research/math-fleet/workers/w12/LANE.md')
entry(R/'checkpoint14-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint14-entries.json';put(target,json.dumps(entries,ensure_ascii=False))
print(json.dumps(dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,
 entries_chars=len(target.read_text()),entries_sha256=sha(target),original_solved=False),indent=2))
