#!/usr/bin/env python3
"""Freeze the independently replayed range, grid and exact-cover certificates."""
from pathlib import Path
from datetime import datetime, timezone
import base64, gzip, hashlib, io, json, shutil, tarfile

R=Path(__file__).resolve().parents[1]
OLD=R/'checkpoint-12'; OUT=R/'checkpoint-13'; WORK=R/'checkpoint13-reproduction'
PREFIX='research/math-fleet/workers/w12/jsp-000550/'
PARENT='5eaf0fe8e68095203cd355235d28ab80566ac990'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s): p.parent.mkdir(parents=True,exist_ok=True); p.write_text(s)
def dump(p,x): put(p,json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def cp(p,q): q.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(p,q)

groups=[
 'search2/original-prime-support/SUPPORT_SHA256SUMS',
 'search2/original-band-limit/BAND_SHA256SUMS',
 'search2/original-large-height/LARGE_SHA256SUMS',
 'search2/original-coefficient-separations/SPARSE_SHA256SUMS',
 'c/ratio6/root-number/MANIFEST.sha256',
 'c/ratio6/extra-symbols/MANIFEST.sha256',
 'c/ratio6/ct-conics/FIRST_SHA256SUMS',
 'general/ratio2/matching-pairing/verified/CLASS10649644_SHA256SUMS',
 'general/ratio2/matching-pairing/verified/CLASS2277420_SHA256SUMS',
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
for n in ['CHECKPOINT_THIRTEEN_REVIEW.md','PRIME_SUPPORT_REVIEW.md','LARGE_HEIGHT_REVIEW.md',
 'SELMER_AND_COVER_REVIEW.md','replay_checkpoint13.py','replay_ratio2.py',
 'root_number_prime_audit.gp','class304_cover_audit.gp','checkpoint12-publication.json','prepare_checkpoint13.py']:
 selected.add(R/'root'/n)
replays=sorted((R/'root/checkpoint13-replay').glob('*.receipt.json'))
assert len(replays)==8,len(replays)
for p in replays:
 a=json.loads(p.read_text()); assert a['returncode']==0 and a['stderr_empty']
 assert all(sha(R/n)==h for n,h in a['source_sha256'].items()),p
selected.update(p for p in (R/'root/checkpoint13-replay').iterdir() if p.is_file())
magma=json.loads((R/'root/magma-brave/checkpoint13-receipt.json').read_text())
selected.add(R/'root/magma-brave/checkpoint13-receipt.json')
for row in magma['rows']:
 for key in ['input','output']:
  p=R/row[key];assert sha(p)==row[key+'_sha256'];selected.add(p)
selected.add(R/'general/ratio2/matching-pairing/pair_quartics.m')

for p in [OUT,WORK]:
 if p.exists(): shutil.rmtree(p)
shutil.copytree(OLD,OUT)
for p in sorted(selected): cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
dump(OUT/'descent/CHECKPOINT_THIRTEEN_VERIFIED_MANIFESTS.json',verified)
put(OUT/'descent/CHECKPOINT_THIRTEEN_REVIEW.md',(R/'root/CHECKPOINT_THIRTEEN_REVIEW.md').read_text())
put(OUT/'all-length/PRIME_SUPPORT_AND_GRID.md','''# Prime-support height exclusion and large-height grids

For some absolute d,rho>0,C>1 and all sufficiently large k, every disjoint
pair with log m<=d*(log k)^(3/2)/sqrt(log log k) has at least rho*k/log k
primes in (k,Ck] dividing a later entry and no earlier entry. The constants
and starting threshold are not evaluated. Fixed lengths remain open.

At log m>100k^12 a one-way LCM divisibility forces at least k*d distinct
shared prime bases, where d=deg((b/a)^(1/k))>=k/log_2(k). For prime k,
the shared-prime grid is complete with k^2 edges. This is a necessary
condition, not an impossibility proof. Fixed prime bands alone fail at
greater heights; explicit pairs in the packet agree throughout the band
but have different full LCMs.

Under equality, prime m-n with b<=65 and prime m+n+k+1 with b<=12000k
are excluded at every height. A precise composite variant and sparse
numerator finiteness corollary retain their stated additional hypotheses.

* [Prime-support proof](../descent/sources/search2/original-prime-support/PRIME_SUPPORT.md)
* [Primary sources](../descent/sources/search2/original-prime-support/SOURCES.md)
* [Independent analytic review](../descent/sources/root/PRIME_SUPPORT_REVIEW.md)
* [Large-height proof](../descent/sources/search2/original-large-height/LARGE_HEIGHT.md)
* [Independent large-height review](../descent/sources/root/LARGE_HEIGHT_REVIEW.md)
* [Exact subfamilies](../descent/sources/search2/original-coefficient-separations/COEFFICIENT_SEPARATION.md)
* [Actual replay receipts](../descent/sources/root/checkpoint13-replay/)

The finite checks support the exact implementation. The unbounded
statements rely on the reviewed mathematical proofs, not finite search.
No complete original solution or historical novelty is asserted.
''')
put(OUT/'ratio-two/EXACT_QUARTIC_COVERS.md','''# Two exact matching quartic covers

The original matching Selmer conics for masks10649644 and2277420 now
have exact points over the degree-15 field. Each produces a nonsingular
binary quartic with the same normalized I,J. Both full covering maps
were independently replayed by the root, using the original matching
representatives. These are auxiliary conic points, not rational points
on the quartics or a solution of the coefficient-two case.

* [First cover](../descent/sources/general/ratio2/matching-pairing/verified/GIVEN_CLASS_10649644.md)
* [Second cover](../descent/sources/general/ratio2/matching-pairing/verified/GIVEN_CLASS_2277420.md)
* [Independent review](../descent/sources/root/SELMER_AND_COVER_REVIEW.md)
* [First replay](../descent/sources/root/checkpoint13-replay/two-class10649644.receipt.json)
* [Second replay](../descent/sources/root/checkpoint13-replay/two-class2277420.receipt.json)

Cassels--Tate evaluation, the full rank obligation and the remaining
original directions are unresolved in these certificates. The exact
Magma pairing input and its separately labelled execution record are
preserved. Computational attempts do not imply a pairing value.
''')
put(OUT/'ratio-six/EXTENDED_SELMER_AND_COVER.md','''# Larger constructed Selmer space and an exact cover

Nine presentations with the exact relation240 generate a subspace U
of dimension8. Its intersections with Sel2(E0)=Sel2(E3) and
Sel2(E40)=Sel2(E43) are <b,h0,c> and <b,h40,h43,c>, of dimensions3
and4. These are lower bounds for full global Selmer dimensions.

The new common class c=304=448 modulo240 has an explicit binary
quartic. A displayed norm witness, the original conic, square scalings
and the full elliptic covering map were checked independently by the
root. No global point of this quartic or pairing value is asserted.

The local root-number signs E0,E3:+1 and E40,E43:-1 are also replayed,
with independent prime certification. No algebraic rank parity follows
in this packet. The global classes0,3,43 remain unresolved; the complete
earlier exclusion of rootclass40 is retained.

* [Extended Selmer proof](../descent/sources/c/ratio6/extra-symbols/EXTENDED_SELMER.md)
* [Quartic construction](../descent/sources/c/ratio6/ct-conics/CLASS304_QUARTIC.md)
* [Local root numbers](../descent/sources/c/ratio6/root-number/ROOT_NUMBERS.md)
* [Independent review](../descent/sources/root/SELMER_AND_COVER_REVIEW.md)
* [Actual replay receipts](../descent/sources/root/checkpoint13-replay/)
''')

members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/CHECKPOINT_THIRTEEN_MANIFEST.json',members)
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tf:
 for row in members:
  b=(WORK/row['path']).read_bytes();info=tarfile.TarInfo(row['path']);info.size=len(b);info.mode=0o644;info.mtime=0;tf.addfile(info,io.BytesIO(b))
arc=OUT/'reproduction/prime-support-grid-and-exact-covers.tar.gz'
arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))
status=json.loads((OUT/'status.json').read_text())
status.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat())
status['prime_support_height_exclusion']=dict(
 statement='For some absolute d,rho>0,C>1 and all large k, every disjoint pair with log m<=d*(log k)^(3/2)/sqrt(log log k) has at least rho*k/log k primes in (k,Ck] hitting only the later block.',
 excludes_one_way_prime_support_containment=True,constants_evaluated=False,exceptional_threshold_evaluated=False,
 independent_symbolic_review=True,primary_statements_root_verified=True,finite_controls_root_replayed=True,
 original_solved=False,end_to_end_lean_checked=False,novelty_claimed=False,proof='all-length/PRIME_SUPPORT_AND_GRID.md')
status['large_height_shared_prime_grid']=dict(hypotheses=['k>=3','m>=n+k','M(m,k)|M(n,k)','log m>100k^12'],
 coefficient_degree='d=deg_Q((b/a)^(1/k))>=k/log_2(k)',distinct_shared_prime_lower_bound='k*d',
 primitive_case='d=k, in particular prime k: k^2 distinct shared prime bases, one unique cross edge each',
 edge_gcd_upper='m^(1/(d-3/4))',primitive_edge_gcd_lower='m^(1/(4k-3))',
 complete_grid_impossible_proved=False,actual_root_replay=True,proof='all-length/PRIME_SUPPORT_AND_GRID.md')
status['fixed_prime_band_limitation']=dict(full_band_valuations_agree=True,full_lcms_equal=False,
 bound_from_origin_zero='2*binom(5*pi(Y),pi(Y))+1 aligned blocks',
 arbitrary_window_bound='2*(binom(9*pi(Y),pi(Y))+pi(Y)+1) aligned blocks',
 exact_examples=4,first_distinguishing_primes=[23,43,53,73],actual_root_replay=True)
status['complete_separation_subfamilies']=dict(equal_lcms_required=True,
 excluded=['prime Delta and b<=65','prime H and b<=12000*k','Delta divides one earlier entry, is coprime to the other offsets, and b<=65'],
 arbitrary_height=True,arbitrary_length=True,sparse_numerator_finiteness='Fixed omega(b) and a prime-power divisor >=D^(1/2+eta), eta>0 fixed; D=Delta or H',
 finite_exception_list_enumerated=False,proof='all-length/PRIME_SUPPORT_AND_GRID.md')
status['ratio_two_reduction']['exact_matching_quartics']=dict(masks=[10649644,2277420],
 original_conic_witnesses_verified=True,full_polynomial_covering_maps_verified=True,common_normalized_invariants=True,
 root_replayed=True,quartic_rational_points_determined=False,pairing_value_certified=False,
 full_rank_upper_bound_changed=False,proof='ratio-two/EXACT_QUARTIC_COVERS.md')
status['ratio_six_reduction']['extended_constructed_selmer']=dict(presentation_classes=9,dimension=8,
 relation_mask=240,new_class_masks=[304,448],exact_intersections={'0,3':['b','h0','c'],'40,43':['b','h40','h43','c']},
 full_selmer_upper_bound=False,class43_selmer_dimension_lower_bound=4,root_replayed=True,
 original_direction_exclusion=False,proof='ratio-six/EXTENDED_SELMER_AND_COVER.md')
status['ratio_six_reduction']['exact_class304_quartic']=dict(norm_input_rational_norms=[1,-21306969],
 original_conic_verified=True,full_polynomial_elliptic_map_verified=True,root_replayed=True,
 class_group_or_grh_premise=False,quartic_rational_point_known=False,pairing_value_certified=False)
status['ratio_six_reduction']['root_numbers']=dict(signs={'0':1,'3':1,'40':-1,'43':-1},
 dyadic_precision_checked=True,prime_support_certified=True,root_replayed=True,algebraic_rank_parity_inferred=False)
status['ratio_six_reduction']['remaining_obligation']='Classify global directions in classes0,3,43. Constructed Selmer dimensions are at least3 for E0/E3 and4 for E40/E43. New explicit quartic c enables a proposed Cassels--Tate test; its pairing and global rank consequences remain to be proved.'
status['brave_magma_checkpoint13']=dict(rows=magma['rows'],pairing_input='descent/sources/general/ratio2/matching-pairing/pair_quartics.m',
 checked_pairing_value=None,complete_original_submission=False)
status['remaining_gap']='Original all-length conjecture open. Stronger prime-support height range excluded eventually, without numerical threshold. Large heights force shared-prime grids without contradiction. Complete length-five coefficients4/3 and3 and root exclusions coefficient2/class4, coefficient6/class40 retained. Five full coefficients, global pairing/rank/classification and arbitrary lengths remain unresolved.'
status['checkpoint_thirteen_reproduction_archive']=dict(file=str(arc.relative_to(OUT)),sha256=sha(arc),
 manifest='reproduction/CHECKPOINT_THIRTEEN_MANIFEST.json',members=len(members))
assert len(status['kernel_checked_research_files'])==28 and len(status['complete_coefficient_cases'])==2
assert not status['original_problem_solved'] and not status['complete_lean_solution'] and not status['ratio_two_reduction']['ratio_solved']
assert status['justin_submission'] is None and status['upstream_merge'] is None
dump(OUT/'status.json',status)

readme=(OUT/'README.md').read_text();start=readme.index('## Current proof obligations');end=readme.index('## Checked results retained')
readme=readme[:start]+'''## Current proof obligations

[Checkpoint thirteen](descent/CHECKPOINT_THIRTEEN_REVIEW.md) proves a stronger
[prime-support height exclusion](all-length/PRIME_SUPPORT_AND_GRID.md),
large-height shared-prime restrictions and exact separation subfamilies.
The unbounded original remains open; no numerical exceptional threshold
or contradiction to the large-height grid has been established.

[Two coefficient-two quartics](ratio-two/EXACT_QUARTIC_COVERS.md) and a new
[coefficient-six cover and Selmer space](ratio-six/EXTENDED_SELMER_AND_COVER.md)
have exact independently replayed certificates. Auxiliary conic points
construct covers; they do not solve those covers or give a pairing value.
Root-number signs are verified without inferring algebraic rank parity.

The complete coefficient cases4/3 and3, root exclusions coefficient2/class4
and coefficient6/class40, and all28 kernel-checked Lean research sources
are retained. Five full length-five coefficients and arbitrary lengths
remain unresolved. No complete original submission, organizer acceptance,
award or original-solution upstream merge is claimed.

'''+readme[end:];put(OUT/'README.md',readme)
for rel,title,target in [('descent/README.md','Checkpoint thirteen','CHECKPOINT_THIRTEEN_REVIEW.md'),
 ('ratio-two/README.md','Exact quartic covers','EXACT_QUARTIC_COVERS.md'),
 ('ratio-six/README.md','Extended Selmer space and cover','EXTENDED_SELMER_AND_COVER.md')]:
 with (OUT/rel).open('a') as f:f.write('\n## '+title+'\n\n[Checkpoint thirteen]('+target+'). The original remains open.\n')
with (OUT/'reproduction/README.md').open('a') as f:f.write('''
## Checkpoint thirteen

Extract `prime-support-grid-and-exact-covers.tar.gz` after the preceding
ten archives. `CHECKPOINT_THIRTEEN_MANIFEST.json` lists exact sources and
receipts. The individual proof notes give the portable commands; use
Python3 and PARI/GP2.17.2. Eight root replay receipts record actual runs,
empty stderr and exact expected outputs. The root's extra covering-map
and prime-support audits are included. Discovery class-group calculations
are not premises for the explicitly supplied witnesses.

The large-height and prime-support claims require the mathematical proofs,
not just the finite controls. Magma timeouts and cancellations are recorded
as such. No unfinished calculation supplies a rank or pairing result.
''')
put(R/'checkpoint13-LANE.md','''# w12 - JSP-000550 / Erdos677

Branch: `research/math-fleet/w12-justin-20261204`.
Claim: https://github.com/tharunekam/math-work/issues/59 .
Operations key: `justin-sun:jsp-000550`; run `w12-justin-20261204`, generation1.

Original open. Checkpoint thirteen saves the stronger prime-support height
theorem, large-height grid constraints, exact separation subfamilies, two
coefficient-two quartic covers, the enlarged coefficient-six constructed
Selmer space and its new quartic, and verified local root numbers. Eight
actual root replays and the reviewed proofs are preserved. All28 previous
kernel-checked Lean research files and complete coefficient/root exclusions
remain available. There is no complete Justin submission or upstream merge.

See `jsp-000550/descent/CHECKPOINT_THIRTEEN_REVIEW.md` and `status.json`.
General worker: coefficient2 pairing; coefficient worker: coefficient6
pairing; all-length worker: coupled grid and prime-support constraints.
Root reviews, replays and publishes. No second original is claimed.
Continuation defers to a live owner and renews this claim by exact CAS.
''')
put(R/'checkpoint13-index.md','''# JSP-000550 / Erdos677

w12 branch `research/math-fleet/w12-justin-20261204`, claim issue59.
Packet: `research/math-fleet/workers/w12/jsp-000550/README.md`.
Original open. Checkpoint thirteen adds a stronger prime-support height
exclusion, large-height grid conditions, exact separation subfamilies and
independently checked quartic covers and Selmer structure. Complete cases
4/3 and3 and root exclusions coefficient2/class4, coefficient6/class40 are
retained. No complete submission, acceptance, prize or upstream merge.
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
entry(R/'checkpoint13-LANE.md','research/math-fleet/workers/w12/LANE.md')
entry(R/'checkpoint13-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint13-entries.json';put(target,json.dumps(entries,ensure_ascii=False))
print(json.dumps(dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,
 entries_chars=len(target.read_text()),entries_sha256=sha(target),original_solved=False),indent=2))
