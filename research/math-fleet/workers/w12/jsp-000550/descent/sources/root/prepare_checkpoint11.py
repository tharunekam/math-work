#!/usr/bin/env python3
"""Freeze reviewed root-class reductions and original all-length height bounds."""
from pathlib import Path
from datetime import datetime,timezone
import base64,gzip,hashlib,io,json,shutil,tarfile
R=Path(__file__).resolve().parents[1];OLD=R/'checkpoint-10';OUT=R/'checkpoint-11';WORK=R/'checkpoint11-reproduction'
PREFIX='research/math-fleet/workers/w12/jsp-000550/';PARENT='342828f40192e009e8341b50b572ab5f08fcd9ca'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def dump(p,x):put(p,json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def cp(p,q):q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
groups=['general/ratio2/twist7-certificate/MANIFEST.sha256','general/ratio2/twist7-certificate/DEPENDENCIES.sha256',
 'c/ratio6/mask40/MANIFEST.sha256','c/ratio6/mask40/DEPENDENCIES.sha256','general/review6/MANIFEST.sha256',
 'c/ratio6/twist7-review/REVIEW_SHA256SUMS','c/ratio6/POINTED_SHA256SUMS',
 'search2/original-product-owners/OWNER_SHA256SUMS','search2/original-product-owners/DEPENDENCIES.sha256',
 'search2/original-gap-powers/GAP_POWER_SHA256SUMS']
selected=set();verified=[]
for name in groups:
 p=R/name;selected.add(p);rows=[]
 for line in p.read_text().splitlines():
  h,rel=line.split(maxsplit=1);f=(p.parent/rel).resolve()
  assert f.is_relative_to(R.resolve()) and sha(f)==h,(name,rel)
  selected.add(f);rows.append(dict(path=str(f.relative_to(R)),sha256=h))
 verified.append(dict(manifest=name,sha256=sha(p),verified_members=rows))
for name in ['CHECKPOINT_ELEVEN_REVIEW.md','replay_next_local_packets.py','replay_checkpoint11_extra.py','replay_six_pointed.py',
 'replay_product_owners.py','replay_ratio2.py','checkpoint10-publication.json','prepare_checkpoint11.py']:
 selected.add(R/'root'/name)
for d in ['next-local-replay','checkpoint11-extra-replay','six-pointed-replay','product-owner-replay']:
 selected.update(p for p in (R/'root'/d).iterdir() if p.is_file())
for d in ['next-local-replay','checkpoint11-extra-replay']:
 for p in (R/'root'/d).glob('*.receipt.json'):
  a=json.loads(p.read_text());assert a['returncode']==0 and a['stderr_empty']
  assert all(sha(R/n)==h for n,h in a['source_sha256'].items())
for d in ['six-pointed-replay','product-owner-replay']:
 a=json.loads((R/'root'/d/'receipt.json').read_text())
 assert all(x['returncode']==0 and x['stderr_empty'] for x in a['replays'])
 assert all(sha(R/n)==h for n,h in a['source_sha256'].items())
for p in (OUT,WORK):
 if p.exists():shutil.rmtree(p)
shutil.copytree(OLD,OUT)
for p in sorted(selected):cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
dump(OUT/'descent/CHECKPOINT_ELEVEN_VERIFIED_MANIFESTS.json',verified)
put(OUT/'descent/CHECKPOINT_ELEVEN_REVIEW.md',(R/'root/CHECKPOINT_ELEVEN_REVIEW.md').read_text())
put(OUT/'ratio-six/README.md','''# Coefficient six: one root class excluded

For equal length-five LCMs with product coefficient6, rootclass40 is impossible
at every height. The complete coefficient-six case remains open: rootclasses
0,3,43 remain, including the actual overlapping centers(3,4) in43.

The certified rank-six rational Jacobian and two independent implementations
give a complete modulo-four contradiction at3 and7 for class40. Seven is
handled through its resolved bad-reduction model. Both complete replays were
actually executed by the primary agent with empty stderr and exact receipts.

* [Full proof](../descent/sources/c/ratio6/mask40/MASK40_EXCLUSION.md)
* [Independent proof and implementation](../descent/sources/general/review6/REVIEW.md)
* [Primary replay](../descent/sources/root/next-local-replay/six40.receipt.json)
* [Independent replay](../descent/sources/root/checkpoint11-extra-replay/six40-independent.receipt.json)
* [Known rank-two saturation results](../descent/sources/c/ratio6/POINTED_SATURATIONS.md)
* [Saturation replay](../descent/sources/root/six-pointed-replay/receipt.json)

The saturation results alone do not give a global rank upper bound for the
open curves. None of these coefficient-six proofs is end-to-end Lean.
''')
put(OUT/'ratio-two/TWIST7_REDUCTION.md','''# Coefficient two: one matching cover remains

Rootclass4 is completely excluded. In the remaining rootclass7, the complete
dyadic/good-prime/ternary sieve leaves matching mask13975888 and four global
coefficient classes modulo24. The overlapping centers(7,8) survive with their
correct signed ordinate. Rational points on this final cover are not classified.
The full coefficient-two case and the original conjecture remain open.

* [Primary proof](../descent/sources/general/ratio2/twist7-certificate/TWIST7_REDUCTION.md)
* [Independent ternary review](../descent/sources/c/ratio6/twist7-review/TERNARY_REVIEW.md)
* [Complete primary replay](../descent/sources/root/next-local-replay/twist7.receipt.json)
* [Independent ternary replay](../descent/sources/root/checkpoint11-extra-replay/twist7-independent.receipt.json)

The independent review checks the new ternary model, all21 specialization
cells and all76 logarithm cells with a different second-order integration.
Its scope does not include reimplementing the seven good-prime tables.
All root replays exited zero with empty stderr and exact output matches.
''')
put(OUT/'all-length/CHECKPOINT_ELEVEN.md','''# Effective height bounds for separation types

Write Delta=m-n, H=m+n+k+1 and lambda_k=lcm(1,...,k), with n>=0,m>=n+k,k>=2.
Under the stronger one-way assumption M(m,k)|M(n,k):

* If Delta or H is a prime power, m<(k+1)exp(2.07766k).
* If either contains a prime-power divisor at least its (1/2+eta)-th power,
  m<(1+1/k)exp(1.03883k(1+1/eta)).
* For each fixed t, an effectively computable C_t bounds m by exp(C_t k^2)
  for every k>t whenever Delta or H has at most t distinct prime divisors.

These statements leave unexhausted finite ranges for each specified length.
They do not exclude arbitrary separations or solve the original conjecture.

* [Exact prime-power inequalities and proof](../descent/sources/search2/original-gap-powers/PRIME_POWER_SEPARATION.md)
* [Uniform few-prime-base proof](../descent/sources/search2/original-gap-powers/FEW_PRIME_BASES.md)
* [Actual checker receipt](../descent/sources/root/checkpoint11-extra-replay/gap-powers.receipt.json)
* [Fixed-length contact bounds](../descent/sources/search2/original-product-owners/CONTACT_BOUND.md)
* [Separate unequal near-collision constructions](../descent/sources/search2/original-product-owners/NEAR_COLLISIONS.md)
* [Contact and control replay](../descent/sources/root/product-owner-replay/receipt.json)

The exact checker covers57096 disjoint arithmetic pairs and all defect-residue
pairs through k7. Symbolic proofs establish the unrestricted implications.
These results are mathematical/CAS research and are not end-to-end Lean.
''')
members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/CHECKPOINT_ELEVEN_MANIFEST.json',members)
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tf:
 for row in members:
  b=(WORK/row['path']).read_bytes();info=tarfile.TarInfo(row['path']);info.size=len(b);info.mode=0o644;info.mtime=0;tf.addfile(info,io.BytesIO(b))
arc=OUT/'reproduction/local-reductions-and-gap-bounds.tar.gz';arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))
status=json.loads((OUT/'status.json').read_text());status.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat())
status['ratio_two_reduction']['rootclass7_one_cover_reduction']=dict(matching_mask=13975888,global_coefficient_modulus=24,
 surviving_mod8=[[2,0,1,2],[2,0,1,6]],surviving_mod3=[[0,2,1,1],[2,0,1,1]],signed_mod27_cells=21,signed_mod243_log_cells=76,
 all_height_necessary_conditions=True,full_rational_points_classified=False,independent_ternary_log_replay=True,proof='ratio-two/TWIST7_REDUCTION.md')
status['ratio_two_reduction']['remaining_obligation']='Class4 excluded. Class7 now has one matching cover13975888 and four coefficient classes mod24. Classify all relevant rational directions there or certify elliptic rank at most5; the existing complete known-saturation classification would then close this coefficient.'
status['ratio_six_reduction']=dict(ratio_solved=False,rational_jacobian_rank=6,root_squareclasses_before=[0,3,40,43],remaining_root_squareclasses=[0,3,43],
 rootclass40_exclusion=dict(solved=True,height_restriction=None,global_coefficient_modulus=4,local_primes=[3,7],signed_septenary_cells=14,septenary_special_two_group_order=64,
 parity_vectors_per_mask=128,joint_survivors=[32,32,0,32],independent_implementation=True,actual_primary_and_independent_root_replay=True),
 known_saturation_directions={'0':['0','infinity'],'40':['-3/10','6'],'43':['-16/9','4/3']},
 known_saturation_signed_tuples={'0':1168,'40':1280,'43':1408},known_saturation_ranks={'0':2,'40':2,'43':2},
 global_elliptic_rank_upper_bounds_proved=False,rootclass3_has_known_origin=False,overlap_centers=[3,4],end_to_end_lean_checked=False,proof='ratio-six/README.md')
status['all_length_effective_height_bounds']=dict(one_way_lcm_divisibility=True,prime_power_gap_or_reflected_sum='m<(k+1)exp(2.07766k)',
 large_prime_power_factor='D has prime-power divisor >=D^(1/2+eta) implies m<(1+1/k)exp(1.03883k(1+1/eta))',
 bounded_distinct_prime_bases='For fixed t and all k>t, omega(m-n)<=t or omega(m+n+k+1)<=t implies m<=exp(C_t*k^2), with effectively computable C_t',
 remaining_finite_ranges_exhausted=False,exact_arithmetic_control_pairs=57096,periodic_residue_pairs_exhausted_through_length=7,
 end_to_end_lean_checked=False,proof='all-length/CHECKPOINT_ELEVEN.md')
status['remaining_gap']='Original all-length conjecture open. Complete length-five coefficients4/3 and3. Coefficient2 class4 and coefficient6 class40 excluded at every height; coefficient2 has one surviving matching cover, coefficient6 has classes0,3,43. Five full coefficient ratios remain. New all-length separation height bounds leave finite unexhausted ranges and arbitrary separations.'
status['remaining_gap']=status['remaining_gap'].replace('coefficients4/3 and3','coefficients 4/3 and 3')
status['checkpoint_eleven_reproduction_archive']=dict(file='reproduction/local-reductions-and-gap-bounds.tar.gz',sha256=sha(arc),manifest='reproduction/CHECKPOINT_ELEVEN_MANIFEST.json',members=len(members))
assert len(status['kernel_checked_research_files'])==28 and len(status['complete_coefficient_cases'])==2
assert not status['original_problem_solved'] and not status['complete_lean_solution'] and not status['ratio_two_reduction']['ratio_solved']
assert status['justin_submission'] is None and status['upstream_merge'] is None
dump(OUT/'status.json',status)
readme=(OUT/'README.md').read_text();start=readme.index('## Current proof obligations');end=readme.index('## Checked results retained')
readme=readme[:start]+'''## Current proof obligations

[Checkpoint eleven](descent/CHECKPOINT_ELEVEN_REVIEW.md) adds a complete
all-height exclusion of coefficient-six rootclass40, using its rank-six
Jacobian and independently checked bad-prime specialization at3 and7.
[Coefficient-six proof and remaining classes](ratio-six/README.md).

Coefficient-two rootclass4 remains completely excluded. Rootclass7 is now
reduced to one matching cover and four coefficient classes modulo24;
the actual overlapping centers(7,8) survive.
[The one-cover reduction](ratio-two/TWIST7_REDUCTION.md) is not yet a
complete rational-point classification.

[New all-length height bounds](all-length/CHECKPOINT_ELEVEN.md) apply when
the separation or reflected sum is a prime power, has a sufficiently large
prime-power factor, or has a fixed bounded number of distinct prime divisors.
The resulting finite ranges have not been exhausted.

The complete coefficient cases4/3 and3 and all28 kernel-checked Lean research
sources remain preserved. The coefficient and rootclass proofs are not
end-to-end Lean formalizations. The original problem, five full coefficient
ratios and the stated global rank/classification obligations remain open.
No complete original submission, acceptance, award or upstream merge is claimed.

'''+readme[end:];put(OUT/'README.md',readme)
with (OUT/'descent/README.md').open('a') as f:f.write('\n## Checkpoint eleven\n\n[Reviewed new exclusions, reductions and height bounds](CHECKPOINT_ELEVEN_REVIEW.md).\nEarlier headings retain their historical scope. The original remains open.\n')
with (OUT/'ratio-two/README.md').open('a') as f:f.write('\n## One remaining matching cover\n\n[Checkpoint eleven](TWIST7_REDUCTION.md) leaves mask13975888 and four classes\nmodulo24 in rootclass7. Rational points on this cover remain unclassified.\n')
with (OUT/'reproduction/README.md').open('a') as f:f.write('''
## Checkpoint eleven

Extract `local-reductions-and-gap-bounds.tar.gz` after the preceding eight
archives. `CHECKPOINT_ELEVEN_MANIFEST.json` lists every source and receipt.
Use PARI/GP2.17.2, Python3 and the previously recorded NumPy dependency.

```sh
python3 general/ratio2/twist7-certificate/replay.py --gp /path/to/gp
python3 c/ratio6/twist7-review/review.py --gp /path/to/gp
python3 c/ratio6/mask40/replay.py --gp /path/to/gp
python3 general/review6/review.py /path/to/gp
python3 search2/original-gap-powers/verify_gap_powers.py
```

Compare outputs to the corresponding frozen receipts. The pointed-saturation
and product-owner notes give their separate replay commands. All commands
must exit zero with empty stderr. Actual root receipts preserve timings,
source hashes and exact-output comparisons. Optional infinity witnesses are
research observations and are not premises of the complete exclusions.
''')
lane='''# w12 - JSP-000550 / Erdos677

Branch: `research/math-fleet/w12-justin-20261204`.
Claim: https://github.com/tharunekam/math-work/issues/59 .
Operations key: `justin-sun:jsp-000550`; run `w12-justin-20261204`, generation1.

The original remains open. Complete length-five coefficient cases4/3 and3
are retained. Coefficient2 rootclass4 and coefficient6 rootclass40 are now
excluded at all heights with independent implementations and actual replays.
Coefficient2 has one remaining matching cover; coefficient6 has classes0,3,43.
The new all-length separation bounds and all28 kernel-checked research Lean
sources are saved. The coefficient proofs are not end-to-end Lean.

See `jsp-000550/descent/CHECKPOINT_ELEVEN_REVIEW.md` and `status.json` for
the exact scope, checker receipts and remaining obligations. General worker:
coefficient2; coefficient worker: coefficient6; all-length worker: original
product correlations. Root reviews, replays and publishes. No second original
is claimed. No complete Justin submission, acceptance, prize or upstream
solution merge is recorded. Continuation defers to a live owner.
'''
put(R/'checkpoint11-LANE.md',lane)
put(R/'checkpoint11-index.md','''# JSP-000550 / Erdos677

w12 branch `research/math-fleet/w12-justin-20261204`, claim issue59.
Packet: `research/math-fleet/workers/w12/jsp-000550/README.md`.
The original remains open. Complete coefficients4/3 and3; complete exclusions
of coefficient2 rootclass4 and coefficient6 rootclass40. Checkpoint eleven
adds coefficient2's one-cover reduction and all-length separation height bounds.
See the reviewed proof packet and actual checker receipts. No complete Justin
submission, acceptance, prize or upstream solution merge is recorded.
''')
files=[p for p in sorted(OUT.rglob('*')) if p.is_file() and p.name!='MANIFEST.json']
dump(OUT/'MANIFEST.json',[dict(path=str(p.relative_to(OUT)),sha256=sha(p),bytes=p.stat().st_size) for p in files])
entries=[]
def entry(p,target):
 b=p.read_bytes();binary=p.suffix=='.gz'
 if not binary:assert not any(c<32 and c not in (9,10,13) for c in b),str(p)
 entries.append(dict(path=target,mode='100644',type='blob',expected_git_blob_sha=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),encoding='base64' if binary else 'utf-8',content=base64.b64encode(b).decode() if binary else p.read_text()))
for p in sorted(OUT.rglob('*')):
 if p.is_file() and (not (OLD/p.relative_to(OUT)).exists() or p.read_bytes()!=(OLD/p.relative_to(OUT)).read_bytes()):entry(p,PREFIX+str(p.relative_to(OUT)))
entry(R/'checkpoint11-LANE.md','research/math-fleet/workers/w12/LANE.md');entry(R/'checkpoint11-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint11-entries.json';put(target,json.dumps(entries,ensure_ascii=False))
print(json.dumps(dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,
 entries_chars=len(target.read_text()),entries_sha256=sha(target),original_solved=False),indent=2))
