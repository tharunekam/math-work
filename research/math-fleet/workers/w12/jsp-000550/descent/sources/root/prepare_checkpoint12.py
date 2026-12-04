#!/usr/bin/env python3
"""Freeze the independently reviewed polynomial-height and structural packets."""
from pathlib import Path
from datetime import datetime,timezone
import base64,gzip,hashlib,io,json,shutil,tarfile
R=Path(__file__).resolve().parents[1];OLD=R/'checkpoint-11';OUT=R/'checkpoint-12';WORK=R/'checkpoint12-reproduction'
PREFIX='research/math-fleet/workers/w12/jsp-000550/';PARENT='f19267c0380b544971aa8c7b45ea7b38f141595a'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def dump(p,x):put(p,json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def cp(p,q):q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
groups=['general/ratio2/prym-work/PRYM_SHA256SUMS','c/ratio6/mask3/MANIFEST.sha256',
 'c/ratio6/mask3/TRANSFER_SHA256SUMS','c/ratio6/point-search/MANIFEST.sha256',
 'search2/original-center-parity/CENTER_SHA256SUMS','search2/original-polynomial-range/POLYNOMIAL_SHA256SUMS']
selected=set();verified=[]
for name in groups:
 p=R/name;selected.add(p);rows=[]
 for line in p.read_text().splitlines():
  h,rel=line.split(maxsplit=1);f=(p.parent/rel).resolve()
  assert f.is_relative_to(R.resolve()) and sha(f)==h,(name,rel)
  selected.add(f);rows.append(dict(path=str(f.relative_to(R)),sha256=h))
 verified.append(dict(manifest=name,sha256=sha(p),verified_members=rows))
for name in ['CHECKPOINT_TWELVE_REVIEW.md','POLYNOMIAL_RANGE_REVIEW.md','replay_checkpoint12.py',
 'replay_ratio2.py','checkpoint11-publication.json','prepare_checkpoint12.py']:
 selected.add(R/'root'/name)
selected.update(p for p in (R/'root/checkpoint12-replay').iterdir() if p.is_file())
for p in (R/'root/checkpoint12-replay').glob('*.receipt.json'):
 a=json.loads(p.read_text());assert a['returncode']==0 and a['stderr_empty']
 assert all(sha(R/n)==h for n,h in a['source_sha256'].items())
for name in ['root7.txt','six43.txt','receipt.json','root7-integral-grh.txt','six43-integral-grh.txt',
 'staged-receipt.json','length6_ranks.m','length6_ranks.txt','conic8404992.txt','additional-receipt.json']:
 selected.add(R/'root/magma-brave'/name)
for name in ['general/ratio2/prym-work/root7_rank.m','general/ratio2/prym-work/root7_integral_grh.m',
 'general/ratio2/prym-work/min_hints.gp','general/ratio2/prym-work/model.gp',
 'general/ratio2/prym-work/BINOMIAL_PRIOR_WORK.md',
 'c/ratio6/class43_rank.m','c/ratio6/class43_conditional_selmer.m','general/ratio2/matching-pairing/conic8404992.m']:
 selected.add(R/name)
for receipt in ['staged-receipt.json','additional-receipt.json']:
 a=json.loads((R/'root/magma-brave'/receipt).read_text())
 for row in a['rows']:
  assert sha(R/row['input'])==row['input_sha256']
  assert sha(R/row['output'])==row['output_sha256']
assert len(list((R/'root/checkpoint12-replay').glob('*.receipt.json')))==7
for p in (OUT,WORK):
 if p.exists():shutil.rmtree(p)
shutil.copytree(OLD,OUT)
for p in sorted(selected):cp(p,WORK/p.relative_to(R));cp(p,OUT/'descent/sources'/p.relative_to(R))
dump(OUT/'descent/CHECKPOINT_TWELVE_VERIFIED_MANIFESTS.json',verified)
put(OUT/'descent/CHECKPOINT_TWELVE_REVIEW.md',(R/'root/CHECKPOINT_TWELVE_REVIEW.md').read_text())
put(OUT/'all-length/POLYNOMIAL_HEIGHT.md','''# Possible disjoint divisibilities exceed every fixed polynomial

For every fixed real A>0, only finitely many triples n>=0,k>=1,m>=n+k
satisfy m<=k^A and M(m,k)|M(n,k), where M denotes the block LCM.
Thus for every epsilon>0 a sufficiently large possible collision has
k<m^epsilon. Fixed lengths at unbounded height remain unresolved.
No explicit exceptional threshold or complete original solution is claimed.

* [Full arithmetic proof](../descent/sources/search2/original-polynomial-range/POLYNOMIAL_RANGE.md)
* [Uniform reciprocal-prime estimate](../descent/sources/search2/original-polynomial-range/PRIME_PHASE.md)
* [Independent mathematical review](../descent/sources/root/POLYNOMIAL_RANGE_REVIEW.md)
* [Actual root replay](../descent/sources/root/checkpoint12-replay/polynomial.receipt.json)
* [New centered divisibilities](../descent/sources/search2/original-center-parity/CENTERED_CONGRUENCE.md)
* [Centered replay](../descent/sources/root/checkpoint12-replay/center-parity.receipt.json)

The finite controls test arithmetic implementation. The unbounded statements
are proved symbolically using the cited primary analytic results. Neither
packet is an end-to-end Lean formalization. Novelty has not been established.
''')
put(OUT/'ratio-two/PRYM_RANK.md','''# The simplest relative rank shortcut is unavailable

The four-dimensional Prym of the coefficient-two plane quintic has rational
rank at least four. Four explicit grid-point difference classes have
independent logarithms at both 7 and 11. Thus its local closure has dimension
four at those two primes; Jac(C) has rational rank at least eight after
including the known quotient rank four. There is no upper bound claim.

* [Proof and complete source](../descent/sources/general/ratio2/prym-work/PRYM_RANK.md)
* [Order replay](../descent/sources/root/checkpoint12-replay/prym-orders.receipt.json)
* [Seven-adic replay](../descent/sources/root/checkpoint12-replay/prym-7.receipt.json)
* [Eleven-adic replay](../descent/sources/root/checkpoint12-replay/prym-11.receipt.json)

This blocks the rank<4 premise for classical relative linear Chabauty.
The final matching cover13975888 and four classes modulo24 remain unresolved.
The quotient and its rank-four observation have prior literature, noted
in the checkpoint review. No complete coefficient-two solution is claimed.
''')
put(OUT/'ratio-six/SELMER_STRUCTURE.md','''# Unramified twisting and exact intersections of constructed classes

The class-3 twist is everywhere unramified and split at all real and S-places;
its S-class group is even and its quartic is everywhere locally soluble.
The original global point question is not settled.

The four independent constructed classes span U=<b,h0,h40,h43>. Their exact
Selmer intersections are U intersect Sel2(E0)=U intersect Sel2(E3)=<b,h0>
and U intersect Sel2(E40)=U intersect Sel2(E43)=<b,h40,h43>.
The full Selmer groups are not computed. In particular dim Sel2(E43)>=3,
so a bare 2-descent cannot give rank upper bound two. Actual rank is unknown.
Three natural Brauer tests give no original-direction exclusion.

* [Main proof](../descent/sources/c/ratio6/mask3/CLASS3_UNRAMIFIED.md)
* [Exact constructed intersections](../descent/sources/c/ratio6/mask3/TRANSFER_INTERSECTIONS.md)
* [Main replay](../descent/sources/root/checkpoint12-replay/six-mask3.receipt.json)
* [Transfer replay](../descent/sources/root/checkpoint12-replay/six-transfer.receipt.json)

Both full root replays match the frozen receipts with empty stderr.
The complete prior exclusion of rootclass40 remains valid. Classes0,3,43
and the complete coefficient-six case remain open. Targeted finite search
sources are preserved separately as discovery evidence only.
''')
members=[dict(path=str(p.relative_to(WORK)),bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(WORK.rglob('*')) if p.is_file()]
dump(OUT/'reproduction/CHECKPOINT_TWELVE_MANIFEST.json',members)
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as tf:
 for row in members:
  b=(WORK/row['path']).read_bytes();info=tarfile.TarInfo(row['path']);info.size=len(b);info.mode=0o644;info.mtime=0;tf.addfile(info,io.BytesIO(b))
arc=OUT/'reproduction/polynomial-height-and-global-structure.tar.gz';arc.write_bytes(gzip.compress(buf.getvalue(),compresslevel=9,mtime=0))
status=json.loads((OUT/'status.json').read_text());status.update(checkpoint_parent=PARENT,saved_at_utc=datetime.now(timezone.utc).isoformat())
status['all_length_polynomial_height_exclusion']=dict(one_way_lcm_divisibility=True,
 statement='For each fixed A>0 only finitely many disjoint triples satisfy m<=k^A and M(m,k)|M(n,k). Equivalently k<m^epsilon eventually for each fixed epsilon>0.',
 fixed_lengths_classified=False,exceptional_threshold_evaluated=False,primary_analytic_statements_root_verified=True,
 independent_symbolic_root_review=True,actual_exact_control_replay=True,end_to_end_lean_checked=False,novelty_claimed=False,
 proof='all-length/POLYNOMIAL_HEIGHT.md')
status['centered_and_two_diagonal_constraints']=dict(defect_budget='lambda_k/lcm(k,gcd(lambda_k,lcm(m-n,m+n+k+1)))',
 even_common_doubled_center_gcd='g<lambda_k under one-way divisibility; (g/gcd(g,lambda_(k-1)))^2 divides b-a',
 odd_common_center_gcd='(g/gcd(g,lambda_((k-1)/2)))^2 divides bq-ar>0',
 defect_controls=305775,disjoint_center_controls=252351,nontrivial_square_controls=19462,actual_root_replay=True)
status['ratio_two_reduction']['prym_rank_obstruction']=dict(dimension=4,rational_rank_lower_bound=4,
 rational_rank_upper_bound=None,local_full_dimension_primes=[7,11],full_jacobian_rank_lower_bound=8,
 root_replayed=True,integral_center_exclusion=False,proof='ratio-two/PRYM_RANK.md')
status['ratio_six_reduction']['unramified_class3']=dict(everywhere_unramified=True,split_at_all_real_and_S_places=True,
 S=[2,3,5,7,71,2141],S_class_group_order_even=True,quartic_everywhere_locally_soluble=True,global_point_known=False,
 equal_selmer_pairs=[[0,3],[40,43]],constructed_independent_cohomology_classes=['b','h0','h40','h43'],
 exact_intersections_in_constructed_space={'0,3':['b','h0'],'40,43':['b','h40','h43']},
 class43_selmer_dimension_lower_bound=3,class43_global_rank_determined=False,natural_brauer_symbols_exclude=False,
 root_main_and_transfer_replays=True,proof='ratio-six/SELMER_STRUCTURE.md')
status['ratio_six_reduction']['remaining_obligation']='Classify global directions in classes0,3,43. Class43 Selmer dimension is at least3, so bare 2-descent cannot prove rank<=2; find an additional point or higher-descent information. Class3 remains globally undecided.'
status['brave_magma_checkpoint12']=dict(version='V2.30-1',length6_quotient_ranks=[3,3,3,3],length6_solution=False,
 rank_or_selmer_runs_without_upper_bound=4,conditional_runs_used_as_proof=False,conic8404992_returned_point=False,
 complete_original_submission=False,records='descent/sources/root/magma-brave/')
status['remaining_gap']='Original all-length conjecture open. Fixed polynomial heights are eventually excluded, without an evaluated exceptional threshold. Complete length-five coefficients4/3 and3; complete root exclusions coefficient2/class4 and coefficient6/class40. Five full coefficient ratios remain, with coefficient2 final cover and coefficient6 classes0,3,43 globally unresolved.'
status['checkpoint_twelve_reproduction_archive']=dict(file='reproduction/polynomial-height-and-global-structure.tar.gz',sha256=sha(arc),manifest='reproduction/CHECKPOINT_TWELVE_MANIFEST.json',members=len(members))
assert len(status['kernel_checked_research_files'])==28 and len(status['complete_coefficient_cases'])==2
assert not status['original_problem_solved'] and not status['complete_lean_solution'] and not status['ratio_two_reduction']['ratio_solved']
assert status['justin_submission'] is None and status['upstream_merge'] is None
dump(OUT/'status.json',status)
readme=(OUT/'README.md').read_text();start=readme.index('## Current proof obligations');end=readme.index('## Checked results retained')
readme=readme[:start]+'''## Current proof obligations

[Checkpoint twelve](descent/CHECKPOINT_TWELVE_REVIEW.md) proves that possible
disjoint one-way LCM divisibilities eventually exceed every fixed polynomial
in their interval length. [Proof, analytic estimate and independent review](all-length/POLYNOMIAL_HEIGHT.md).
Fixed lengths and the unevaluated exceptional ranges remain unresolved.

[Coefficient-six structure](ratio-six/SELMER_STRUCTURE.md) gives an unramified
twist and exact intersections of the four constructed Selmer classes.
Class43 has Selmer dimension at least three; its global rank is unknown.
[Coefficient-two Prym rank](ratio-two/PRYM_RANK.md) blocks the simplest
relative linear Chabauty rank premise, without excluding the remaining cover.

Complete coefficient cases4/3 and3, coefficient2 rootclass4 and coefficient6
rootclass40 exclusions, and all28 kernel-checked Lean research sources remain
preserved. The coefficient proofs are not end-to-end Lean. The original,
five full coefficient ratios and the global rank/classification obligations
remain open. No complete original submission, acceptance, award or upstream
solution merge is claimed.

'''+readme[end:];put(OUT/'README.md',readme)
with (OUT/'descent/README.md').open('a') as f:f.write('\n## Checkpoint twelve\n\n[Polynomial-height exclusion and arithmetic structure](CHECKPOINT_TWELVE_REVIEW.md).\nThe original remains open; earlier headings retain their historical scope.\n')
with (OUT/'ratio-six/README.md').open('a') as f:f.write('\n## Global structure update\n\n[Checkpoint twelve](SELMER_STRUCTURE.md) proves Selmer dimension at least three\nfor class43 and exact intersections of the constructed subspace. Bare\n2-descent cannot give its rank upper bound two; global rank is unknown.\n')
with (OUT/'ratio-two/README.md').open('a') as f:f.write('\n## Prym rank update\n\n[Checkpoint twelve](PRYM_RANK.md) certifies Prym rank at least four and local\nfull dimension at7 and11. It supplies no further center exclusion.\n')
with (OUT/'reproduction/README.md').open('a') as f:f.write('''
## Checkpoint twelve

Extract `polynomial-height-and-global-structure.tar.gz` after the preceding
nine archives. `CHECKPOINT_TWELVE_MANIFEST.json` lists the exact sources,
receipts and their hashes. Python3, NumPy and PARI/GP2.17.2 are required.
The individual proof notes give portable commands; the root replay helper
records the actual local executable used and every exact-output comparison.

```sh
python3 search2/original-polynomial-range/verify.py
python3 search2/original-center-parity/verify.py
```

Run the Prym and class3 commands from their documented working directories.
Require zero exit status, empty stderr and exact output agreement. The
point-search packet is worker discovery evidence, not a root-replayed proof.
Magma inputs and transcripts are preserved with successful results, timeouts
and errors distinguished explicitly. GRH experiments imply no proof result.
''')
lane='''# w12 - JSP-000550 / Erdos677

Branch: `research/math-fleet/w12-justin-20261204`.
Claim: https://github.com/tharunekam/math-work/issues/59 .
Operations key: `justin-sun:jsp-000550`; run `w12-justin-20261204`, generation1.

The original remains open. Checkpoint twelve proves eventual exclusion of
every fixed polynomial height under disjoint one-way LCM divisibility.
It records centered constraints, exact coefficient-six constructed Selmer
intersections and a coefficient-two Prym rank obstruction, all with reviewed
proofs and actual root replays. The28 kernel-checked Lean research sources
and complete coefficient/root exclusions remain preserved.

See `jsp-000550/descent/CHECKPOINT_TWELVE_REVIEW.md` and `status.json`.
General worker: coefficient2; coefficient worker: coefficient6; all-length
worker: original prime-support correlations. Root reviews, replays and
publishes. No second original is claimed. No complete Justin submission,
acceptance, prize or upstream solution merge is recorded. Continuation
defers to a live owner; the original remains assigned to this lane.
'''
put(R/'checkpoint12-LANE.md',lane)
put(R/'checkpoint12-index.md','''# JSP-000550 / Erdos677

w12 branch `research/math-fleet/w12-justin-20261204`, claim issue59.
Packet: `research/math-fleet/workers/w12/jsp-000550/README.md`.
Original open. Checkpoint twelve proves eventual exclusion of every fixed
polynomial height and records new centered constraints, Selmer structure
and Prym rank certificates. Complete coefficients4/3 and3 and complete
root exclusions coefficient2/class4 and coefficient6/class40 are retained.
No complete Justin submission, acceptance, prize or upstream merge recorded.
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
entry(R/'checkpoint12-LANE.md','research/math-fleet/workers/w12/LANE.md');entry(R/'checkpoint12-index.md','research/justin-sun/jsp-000550/README.md')
target=R/'checkpoint12-entries.json';put(target,json.dumps(entries,ensure_ascii=False))
print(json.dumps(dict(changed_files=len(entries),archive_members=len(members),archive_bytes=arc.stat().st_size,
 entries_chars=len(target.read_text()),entries_sha256=sha(target),original_solved=False),indent=2))
