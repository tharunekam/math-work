"""Build the bounded human summary from accepted records and audited artifacts."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,re
B=Path('/workspace/scratch/860df6b767a1');T=B/'target-analysis';O=T/'w08-verified-results';O.mkdir(exist_ok=True)
REPO='https://github.com/tharunekam/open-math-agents'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def js(p):return json.loads(p.read_text())
state_path=B/'open-math-agents/research/math-fleet/workers/w06/STATE.json'
prior=js(state_path)['completed_targets']
catalog=[]
for target in ['oeis-a349661.R1.H1','oeis-a108068.R1.H1','Erdos853.erdos_853.parts.i.R1.H1']:
 r=next(x for x in prior if x['target_id']==target)
 assert r['checker']['actual_verdict']['verdict']=='accepted' and r['merge']['merged']
 catalog.append({'target':target,'merge':r['merge']['merge_commit_sha'],'proof_sha256':r['artifact']['proof_sha256'],
  'run':r['checker']['run_id'],'artifact':r['checker']['artifact_id'],'pr':int(r['merge']['pr_url'].rsplit('/',1)[1]),
  'record':str(state_path),'scope':r['scope']})
for file in ['ERDOS850_ACCEPTED.json','VIZING_ACCEPTED.json','A279931_ACCEPTED.json','LPX_ACYCLIC_ACCEPTED.json','A343384_ACCEPTED.json']:
 p=T/file;r=js(p);assert r['actual_verdict']['verdict']=='accepted' and r['main_bytes_equal']
 catalog.append({'target':r['target'],'merge':r['merge_commit'],'proof_sha256':r['proof_sha256'],'run':r['run_id'],
  'artifact':r['artifact_id'],'pr':r['pr'],'record':str(p),'record_sha256':sha(p),'scope':r['scope']})
assert len(catalog)==len({c['target'] for c in catalog})==8
helpers=[];runs=[]
for number in [1,2,3,4,5,6]:
 p=T/f'w08-native-run{number}';req=js(p/'evidence/request.json');res=js(p/'evidence/result.json');review=js(p/'INDEPENDENT_RUNTIME_REVIEW.json')
 run=int(res['run_id']);artifact=review['artifact']['id'];ids={h['id'] for h in res['helpers'] if h['status']=='kernel_checked'}
 for item in req['helpers']:
  if item['id'] not in ids:continue
  verdict=next(h for h in res['helpers'] if h['id']==item['id'])
  independent=next(h for h in review['helpers'] if h['id']==item['id'])
  assert independent['status']=='independently_confirmed_kernel_checked'
  assert verdict['compiler_exit_code']==0
  assert len(verdict['axioms'])==2*len(item['declarations'])
  assert all(set(a['axioms'])<={'propext','Classical.choice','Quot.sound'} for a in verdict['axioms'].values())
  helpers.append({'id':item['id'],'source':item['source'],'guard':item['guard'],'declarations':item['declarations'],
   'run':run,'artifact':artifact,'selected_statements':len(item['declarations']),'actual_axiom_reports':len(verdict['axioms'])})
 runs.append({'run':run,'artifact':artifact,'archive_sha256':sha(p/'artifact.zip'),'independent_review_sha256':sha(p/'INDEPENDENT_RUNTIME_REVIEW.json'),
  'aggregate_status':res['status'],'successful_helpers':sorted(ids)})
assert len(helpers)==len({h['id'] for h in helpers})==12
assert sum(h['selected_statements'] for h in helpers)==19
assert sum(h['actual_axiom_reports'] for h in helpers)==38
assert len({d['name'] for h in helpers for d in h['declarations']})==19
ordinary=[]
ordinary_specs=[
 ('joint_carry_bound','JOINT_CARRY_VALUATION_BOUND.md','030e3e1fe91b521e6de77f264c6e7125b6d0b0823e3951893051f1ace570b95b',
  'JOINT_CARRY_VALUATION_EXACT_TARGET_REVIEW.json','note',
  ['JOINT_FINITE_BUDGETS_ROOT_REVIEW.json','SMALL_PRIME_GROWTH_EXACT_CERTIFICATES.json']),
 ('exact_fixed_prime_counts','EXACT_SMALL_PRIME_WINDOW_COUNT.md','2596a9d7673e7e7f0015ead81dd80e8f06e732ca80b7c34ff6ed83e64475ba3c',
  'EXACT_SMALL_PRIME_WINDOW_COUNT_EXACT_TARGET_REVIEW.json','reviewed_note',
  ['EXACT_WINDOW_COUNTS_ROOT_REVIEW.json','EXACT_SMALL_PRIME_WINDOW_COUNTS.json']),
 ('small_prime_local_governor_sharpness','SMALL_PRIME_LOCAL_GOVERNOR_SHARPNESS.md','b7185c3032a59accf871abf0d6932904da092b816fd425e13260d1bce0ef3892',
  'SMALL_PRIME_LOCAL_GOVERNOR_SHARPNESS_EXACT_TARGET_REVIEW.json','reviewed_note',
  ['SMALL_PRIME_LOCAL_GOVERNOR_SHARPNESS_EXAMPLE.json','SMALL_PRIME_GROWTH_EXACT_CERTIFICATES.json']),
 ('fixed_finite_prime_filter_sharpness','FIXED_FINITE_PRIME_FILTER_SHARPNESS.md','b29c1d84a6021b37fa35a9d4a02935d8498e25de342ca5d3271cdce8e0011eb5',
  'FIXED_FINITE_PRIME_FILTER_SHARPNESS_EXACT_TARGET_REVIEW.json','reviewed_note',[]),
 ('general_width_finite_prime_filter_sharpness','GENERAL_FINITE_PRIME_FILTER_SHARPNESS.md','40cb61e550efe589cd5baa9a0cfb7f56e6e38cf85898dcd39a1cabef0d23608a',
  'GENERAL_FINITE_PRIME_FILTER_SHARPNESS_EXACT_TARGET_REVIEW.json','reviewed_note',
  ['GENERAL_FINITE_PRIME_FILTER_FOCUSED_AUDIT.json']),
 ('growing_prime_filter_lower_bound','GROWING_PRIME_FILTER_LOWER_BOUND.md','27a95dedda899e62aaba4374cd62ee5a3dc2b4053c5225fd46e4f8991c00826c',
  'GROWING_PRIME_FILTER_LOWER_BOUND_EXACT_TARGET_REVIEW.json','reviewed_note',[]),
 ('linear_modulus_prime_filter_refinement','LINEAR_MODULUS_PRIME_FILTER_LOWER_BOUND.md','a7792788c503fa1681cd936067682c56cd0001bf9534a43deea59ad0a3f30370',
  'LINEAR_MODULUS_PRIME_FILTER_LOWER_BOUND_CRT_REVIEW.json','reviewed_note',[])]
for kind,note,expected_hash,review_name,note_key,evidence_names in ordinary_specs:
 note_path=(T if kind=='linear_modulus_prime_filter_refinement' else B/'crt-analysis/continuation-0407')/note
 review_path=T/review_name;review=js(review_path)
 assert sha(note_path)==expected_hash==review[note_key]['sha256']
 assert review['status'].startswith('PASS')
 ordinary.append({'kind':kind,'status':'independently_reviewed_ordinary_mathematics_not_Lean',
  'note':{'path':str(note_path),'sha256':expected_hash,'repository_path':'research/math-fleet/workers/w08/runs/20261130T042153Z/ordinary-research/'+note},
  'independent_universal_review':{'path':str(review_path),'sha256':sha(review_path)},
  'integer_evidence':[{'path':str(B/'crt-analysis/continuation-0407'/n),'sha256':sha(B/'crt-analysis/continuation-0407'/n)} for n in evidence_names],
  'counted_as_formal_helper':False,'endpoint_existence_claimed':False})
root_review_path=T/'FIXED_FINITE_PRIME_FILTER_SHARPNESS_ROOT_REVIEW.json'
root_review=js(root_review_path)
fixed_filter_row=next(x for x in ordinary if x['kind']=='fixed_finite_prime_filter_sharpness')
assert root_review['status'].startswith('PASS') and root_review['note_sha256']==fixed_filter_row['note']['sha256']
assert fixed_filter_row['independent_universal_review']['sha256']=='17ad26b0f36ec9dd6ca1ad810b98140e09053448d64075b97834e04d89d660a3'
fixed_filter_row['additional_independent_universal_review']={'path':str(root_review_path),'sha256':sha(root_review_path)}
fixed_filter_row['scope']='For each fixed finite prime set S: Theta_S(X^sigma17) endpoints pass all shifted individual tests at S union {17}, pay the full window at S minus {17}, and fail full-window payment at 17. Constants depend on S; no growing-set, all-prime or R4-alignment conclusion.'
general_row=next(x for x in ordinary if x['kind']=='general_width_finite_prime_filter_sharpness')
assert general_row['independent_universal_review']['sha256']=='f700ea67abcad4bab7bfb6997223dd094711aff694eb7aa80e55a349ab549500'
binary_review_path=T/'BINARY_FIXED_PROGRESSION_INDEPENDENT_REVIEW.json'
assert sha(binary_review_path)=='7c737233db1c31ae1b73157321a59c859610927c8fbfd292d8b3f2dfd6e0c3e0'
general_row['independent_binary_construction_review']={'path':str(binary_review_path),'sha256':sha(binary_review_path)}
general_row['scope']='For each fixed L>=3 and fixed finite prime set S, endpoints passing all shifted individual S-tests but failing whole-window payment at some prime p<L number Theta_{L,S}(X^sigma_L). A stronger fixed-p family pays whole-window tests at S minus {p}. Includes p=2; no growing-parameter, all-prime or R4-endpoint conclusion.'
growing_row=next(x for x in ordinary if x['kind']=='growing_prime_filter_lower_bound')
assert growing_row['independent_universal_review']['sha256']=='e416cadcebd5320654d1ab1e65b4164fd0c98015d810f860500ac451882d5e72'
growing_crt_path=T/'GROWING_PRIME_FILTER_LOWER_BOUND_CRT_REVIEW.json'
assert sha(growing_crt_path)=='fd835119ef23c9928cfa9550c714a0ccf6e5d19f62a3659ff5e4e6130c3877db'
assert js(growing_crt_path)['reviewed_note']['sha256']==growing_row['note']['sha256']
assert js(growing_crt_path)['status'].startswith('PASS')
growing_row['additional_independent_universal_review']={'path':str(growing_crt_path),'sha256':sha(growing_crt_path)}
growing_row['scope']='For each fixed L>=3, the residual small-prime window-failure count after all shifted individual tests at primes r<=Y(X), Y(X)=max(2,floor(log(log X)/(4*log 16))), has lower bound K_L*X^sigma_L*exp(-A_L*sqrt(log X)) and upper bound O_L(X^sigma_L), eventually. Thus log(count)/log(X) tends to sigma_L; also true for endpoint cutoff Y(n). Natural logs. No uniform Theta bound for the growing filter, all-prime governor run or R4 endpoint.'
linear_row=next(x for x in ordinary if x['kind']=='linear_modulus_prime_filter_refinement')
assert linear_row['independent_universal_review']['sha256']=='2386de8467ec0888aade5c155a986e1be19caa6bce60069c4851fb30483eb1e8'
linear_root_path=T/'LINEAR_MODULUS_PRIME_FILTER_LOWER_BOUND_ROOT_REVIEW.json'
assert sha(linear_root_path)=='4090ec5e2f44abd97336877c725f37bc1a5cb5742c3597e5bfacfc488dada7a6'
assert js(linear_root_path)['source_sha256']==linear_row['note']['sha256'] and js(linear_root_path)['status'].startswith('PASS')
linear_row['additional_independent_universal_review']={'path':str(linear_root_path),'sha256':sha(linear_root_path)}
linear_row['scope']='Subset sums of M-1 units cover Z/M, giving digit cost B=M for odd chosen primes and B=3(M-1) for the binary case, hence B<=3M. The improved natural-log cutoff is max(2,floor(log(log X)/(2*log16))). The lower loss is exp(-3*C_L*log(lambda_p)*sqrt(log X)); the small-prime failure count retains logarithmic exponent sigma_L, also with endpoint cutoff. No uniform positive Theta constant, all-prime governor run or R4 endpoint follows.'
baseline_readback=js(O/'PUBLISHED_19_REMOTE_READBACK.json')
baseline_sources=json.loads(next(f['text'] for f in baseline_readback['files'] if f['name']=='sources'))
assert baseline_readback['commit']=='1932497c149d8acab8786ffad8c21d1f0e37f70d'
assert catalog==baseline_sources['accepted_catalog_steps']
assert helpers==baseline_sources['verified_helper_modules'] and runs==baseline_sources['actual_helper_runs']
four_note_readback=js(O/'PUBLISHED_19_FOUR_NOTE_REMOTE_READBACK.json')
four_note_sources=json.loads(next(f['text'] for f in four_note_readback['files'] if f['name']=='sources'))
assert four_note_readback['commit']=='bae4e12245f7b82def55cb2502a1192ce1ec04b2'
assert catalog==four_note_sources['accepted_catalog_steps']
assert helpers==four_note_sources['verified_helper_modules'] and runs==four_note_sources['actual_helper_runs']
six_note_readback=js(O/'PUBLISHED_19_SIX_NOTE_REMOTE_READBACK.json')
six_note_sources=json.loads(next(f['text'] for f in six_note_readback['files'] if f['name']=='VERIFIED_RESULTS_SOURCES.json'))
assert six_note_readback['commit']=='1f0576771df00a1b89127f271fcb6a58eeb3351d'
assert catalog==six_note_sources['accepted_catalog_steps']
assert helpers==six_note_sources['verified_helper_modules'] and runs==six_note_sources['actual_helper_runs']
assert ordinary[:6]==six_note_sources['ordinary_reviewed_results']
refs=[]
for i,c in enumerate(catalog,1):
 refs.extend([f"[c{i}]: {REPO}/blob/{c['merge']}/proofs/{c['target']}.lean",
  f"[ci{i}]: {REPO}/actions/runs/{c['run']}",f"[ca{i}]: {REPO}/actions/runs/{c['run']}/artifacts/{c['artifact']}"])
for i,h in enumerate(helpers,1):
 refs.append(f"[h{i}]: {REPO}/blob/{h['source']['commit']}/{h['source']['path']}")
for i,r in enumerate(runs,1):
 refs.extend([f"[run{i}]: {REPO}/actions/runs/{r['run']}",f"[artifact{i}]: {REPO}/actions/runs/{r['run']}/artifacts/{r['artifact']}"])
refs.extend([
 f"[r4]: {REPO}/blob/3b6b263ff8e2e361638a5e5ba920cb7989d174dc/reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean",
 f"[batch3-source]: {REPO}/tree/377b3cf31d31fa40a85f1ca50aefee09a0165582/research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/batch3",
 f"[ordinary1]: {REPO}/blob/e16e2cd048c982484b69e447a5ffc81beffb38c9/research/math-fleet/workers/w08/runs/20261130T042153Z/ordinary-research/JOINT_CARRY_VALUATION_BOUND.md",
 '[ordinary2]: ordinary-research/EXACT_SMALL_PRIME_WINDOW_COUNT.md',
 '[ordinary3]: ordinary-research/SMALL_PRIME_LOCAL_GOVERNOR_SHARPNESS.md',
 '[ordinary4]: ordinary-research/FIXED_FINITE_PRIME_FILTER_SHARPNESS.md',
 '[ordinary5]: ordinary-research/GENERAL_FINITE_PRIME_FILTER_SHARPNESS.md',
 '[ordinary6]: ordinary-research/GROWING_PRIME_FILTER_LOWER_BOUND.md',
 '[ordinary7]: ordinary-research/LINEAR_MODULUS_PRIME_FILTER_LOWER_BOUND.md',
])
body=r'''# Verified results: exact catalog steps and Erdős396 research

**Verification baseline: 30 November 2026, completed helper runs 1–6.** In `tharunekam/open-math-agents`, the prior and current owned runs have delivered **eight accepted, merged exact catalog steps**. Separately, complete pinned compiler artifacts certify **19 selected Erdős396 declarations across 12 helper modules**, each with a named statement guard: **38 successful axiom reports**. These include the composed semiprime equivalence and the necessary bound of at least $2L$ distinct large prime divisors. The endpoint-existence problem remains open.

## Eight accepted catalog steps

Each source link below identifies the exact proof at its merge commit. “Accepted” refers to the repository's unmodified catalog checker and the recorded merge, with the precise scope shown.

1. **OEIS A349661, R1.H1:** every integer $1\le n\le200$ has natural-number witnesses satisfying $2x^4+2y^2+z^2+4^w=2n$. The range above 200 remains open. [Proof][c1] · [check][ci1] · [artifact][ca1].

2. **OEIS A108068, R1.H1:** the ordered factorial-product representation count attains six at $n=720$. This proves attainment; the universal upper bound of six is still required for the parent maximum claim. [Proof][c2] · [check][ci2] · [artifact][ca2].

3. **Erdős853(i), R1.H1:** if every positive even integer occurs as a consecutive-prime gap, then the least positive even gap missing from the observed prefix tends to infinity. The occurrence premise and unconditional parent remain unresolved. [Proof][c3] · [check][ci3] · [artifact][ca3].

4. **Erdős850, R1.H1:** a certificate with $x\ge2$, $d\ge1$ and $x(x+1)(x+2)(x+d)(x+d+1)(x+d+2)\mid d^k$ yields distinct triples whose corresponding entries have equal prime-factor sets. Existence of that certificate remains the open H2. [Proof][c4] · [check][ci4] · [artifact][ca4].

5. **Vizing's conjecture, R2.H1:** the domination-number inequality holds for finite Cartesian-product graphs when either factor is edgeless, including empty vertex types. The general conjecture remains open. [Proof][c5] · [check][ci5] · [artifact][ca5].

6. **OEIS A279931, R1.H1:** for each $1\le n\le500$, there is a prime strictly between $n^2$ and $(n+1)^2$. The unbounded Legendre conjecture remains open. [Proof][c6] · [check][ci6] · [artifact][ca6].

7. **Stable set meeting longest directed paths, R2.H1:** a finite acyclic digraph has a stable vertex set meeting every longest directed path. This completes the exact acyclic leaf; the cyclic case remains open. [Proof][c7] · [check][ci7] · [artifact][ca7].

8. **OEIS A343384, R1.H1:** every $0\le n\le1000$ has positive natural $a,b,c,d$ with $\lfloor a^3/3\rfloor+\lfloor b^3/4\rfloor+\lfloor c^3/5\rfloor+\lfloor d^6/6\rfloor=n$. The tail above 1000 remains open. [Proof][c8] · [check][ci8] · [artifact][ca8].

These are completed formal obligations in this repository. The finite certificates and known special cases carry no claim of a new numerical record or of solving their broader parent conjectures.

## Nineteen checked Erdős396 helper declarations

Write $C(N)=\binom{2N}{N}$, $W_L(N)=\prod_{j=0}^{L-1}(N-j)$, and $v_p$ for prime valuation. A prime is “paid” when its valuation in $C(N)$ covers its valuation in $W_L(N)$.

**Governor transfer — five declarations.** A governor is a positive integer $m$ satisfying $m\mid C(m)$. The checked module proves: valuation monotonicity from $m$ to $m+j$ when $p\mid m$ and $j<p$; payment transfer from a governor; the unique residue of a window term divisible by $p\ge L$; for $N\ge L$, payment of all primes $p\ge L$ by a whole window of governors; and finally $W_L(N)\mid C(N)$ if the primes $p<L$ are also paid. Existence of such a window is a separate requirement. [Exact source][h1], [run 1][run1], [artifact][artifact1].

**Compact counterexample — four declarations.** At $N=9,541,773,125$, the compiler checks $v_{17}(C(N))=0$, $17^4\mid N-1$, $17^4\mid W_3(N)$, and consequently $W_3(N)\nmid C(N)$. These four declarations certify one concrete obstruction; additional ordinary numerical properties of this example are not included in the formal count. [Exact source][h2], [run 1][run1], [artifact][artifact1].

**Aligned local threshold example — one declaration.** For

$$
N_0=134331613814595916924579668740094717436029261599999,
\qquad M_0=2743489034562276000,
$$

the checked conjunction is $M_0\mid N_0+1$, $v_{23}(W_{19}(N_0))=v_{23}(C(N_0))=19$, and $2N_0<23^{38}$. This certifies alignment and payment at the single prime 23; full-window divisibility is not asserted. [Exact source][h3], [run 1][run1], [artifact][artifact1].

**Exact alignment obstruction — one declaration.** For $L\ge3$, under the reduced-factorial alignment hypotheses in the source, the normalized factors $r_c=(N+1)/c-1$ have no prime divisor at most $L$, satisfy $r_c\equiv-1\pmod3$, are coprime to $c$, and are pairwise coprime. Every window term is nonsquare. Consequently all translated quartic candidates $N=4x^4+j$, $j<L$, are excluded under those hypotheses. [Repaired exact source][h4], [run 2][run2], [artifact][artifact2].

**Balanced semiprime window criterion — one declaration.** Suppose $N\ge L\ge1$, all primes at most $L$ are paid, and for every $1\le c\le L$ there are primes $L<p_c<q_c$ with

$$
N+1-c=cp_cq_c,\qquad
(2c-1)(q_c-p_c)<p_c<2c(q_c-p_c).
$$

Then $W_L(N)\mid C(N)$. This is a complete conditional divisibility theorem; the simultaneous factorizations remain hypotheses. [Exact source][h5], [run 2][run2], [artifact][artifact2].

**Four further statements are now checked**, one declaration each, in [run 3][run3] and its [complete artifact][artifact3], using the [immutable third-batch sources][batch3-source]:

- **Arbitrary-height local family:** for every bound $B$, there are $N,e\ge B$, both at least 19, with $M_0\mid N+1$, $v_{23}(W_{19}(N))=v_{23}(C(N))=e$, and $2N<23^{2e}$. This is an infinite family of aligned, locally paid examples; it does not assert full-window divisibility. [Exact source][h6].
- **Necessary ratio boundary:** for $c\ge1$ and primes $c<p<q$, the inequality $q\ge2cp$ forces $v_q(C(cpq+c-1))=0$. [Exact source][h7].
- **Exact semiprime valuations:** for $c\ge1$ and primes $4c^2<p<q<2cp$, putting $N=cpq+c-1$ gives $v_p(C(N))=\lfloor2(cq\bmod p)/p\rfloor$ and $v_q(C(N))=\lfloor2(cp\bmod q)/q\rfloor$. Both valuations are positive exactly when the two doubled remainders reach their respective primes. [Exact source][h8].
- **Alignment forces large components:** for $L\ge19$, if every prime at most $L$ has a power greater than $L$ dividing $N+1$, then eight distinct such prime powers give $L^8<N+1$. With $N+1=c(pq+1)$, $1\le c\le L$ and $q<2cp$, this yields $pq\ge L^7$ and $p>4L^2$. This arithmetic implication does not require primality of $p,q$. [Exact source][h9].

**Aligned semiprime equivalence — one declaration.** Under the exact alignment hypotheses, $N\ge L\ge19$, full small-prime payment, and simultaneous factorizations $N+1-c=cp_cq_c$ with primes $L<p_c<q_c$, full-window divisibility holds exactly when every $c=1,\ldots,L$ satisfies

$$
q_c<2cp_c,\qquad 2(cq_c\bmod p_c)\ge p_c,\qquad
2(cp_c\bmod q_c)\ge q_c.
$$

This is an equivalence within the stated factorization hypotheses, not an existence theorem. [Exact source][h10], [run 4][run4], [artifact][artifact4].

**Prime-power exclusion and distinct-prime count — two declarations.** For $N\ge L\ge19$, if every prime at most $L$ has a power greater than $L$ dividing $N+1$, a normalized term $N+1-c=cp^e$ with $1\le c\le L$ and prime $p>L$ prevents full-window divisibility. Combining this obstruction with the exact reduced-factorial alignment proves that every fully paid aligned window has **at least $2L$ distinct prime divisors greater than $L$**. The counting theorem assumes no semiprime factorization. [Exclusion source][h11], [count source][h12], [run 6][run6], [artifact][artifact6].

Every listed success was individually verified from complete artifacts: zero compiler exit, exact source/guard assembly, matching runtime before and after, and transitive axiom reports contained in `propext`, `Classical.choice`, `Quot.sound`. The runtime was Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Aggregate failures in runs 1, 2 and 4 leave their individually clean results valid; [run 5][run5] contributed no success, and its [negative artifact][artifact5] is preserved. The two final repairs succeeded in run 6. Failed versions and copied dependencies add nothing to the count.

## Reviewed ordinary quantitative results

These derivations and exact integer calculations have independent mathematical reviews. They are separate from the 19 kernel-checked statements.

**A sharper small-prime budget.** Let $B_L(X)$ count endpoints up to $X$ failing window payment at some prime below $L$, and let $G_L(X)$ count endpoints of length-$L$ governor runs. Joint carry/valuation counting proves $B_L(X)=\Theta_L(X^{\sigma_L})$ for this unrestricted failure set and a successful-window lower bound $G_L(X)-B_L(X)$. At width 19,

$$
\sigma_{19}=\log_{17}(4+\sqrt{33})=0.8035785434\ldots<0.804,
$$

improving the earlier sufficient growth exponent of about $0.9491$. Thus $G_{19}(X)/X^{\sigma_{19}}\to\infty$ along unbounded heights would suffice. No such governor-run lower bound is proved. [Derivation and scope][ordinary1].

**Exact finite-height local counts.** An incoming-carry digit recurrence computes the exact failure count separately for every fixed prime below $L$. Summing across primes remains a union upper bound $U_L(X)$, not an exact union count. At $L=19$, $X=10^{48}$, the bound is exactly $11841705474448313555548545545342515171661$, about $1.18417\cdot10^{-8}$ of the endpoint interval. All 28 prime/height records and four union budgets have an independent integer audit. This strengthens the finite criterion $G_L(X)>U_L(X)$ without establishing that any governor-run count meets it. [Exact count formula and evidence][ordinary2].

**Sharpness after all shifted small-prime tests.** Even restricting to endpoints where every shifted factor passes its own governor test at every prime below 19 leaves $\Theta(X^{\sigma_{19}})$ failures of whole-window payment at 17. The unrestricted exact-local union budget also satisfies $U_{19}(X)\sim B_{19}(X)$. The universal proof uses a fixed family and removes lower-order exceptional sets; its small numerical example is only illustrative. The family does not establish governor conditions at primes at least 19 and is incompatible with the actual R4 alignment. It proves a limitation of this filtering method, not an obstruction to the aligned search. [Proof and exact scope][ordinary3].

**Extension to every fixed finite prime filter.** A carry-preserving injection puts the equality-payment family in any fixed arithmetic progression with modulus coprime to 17, retaining order $X^{\sigma_{19}}$. Consequently, for **any fixed finite prime set $S$**, there are $\Theta_S(X^{\sigma_{19}})$ endpoints where every shifted factor passes its own local governor tests at $S\cup\{17\}$, the full window is paid at $S\setminus\{17\}$, and full-window payment fails at 17. The constants depend on $S$. This extends the filtering obstruction to selected primes above 19 while leaving primes outside the fixed set uncontrolled; no growing-set, all-prime governor, or R4-alignment conclusion follows. [Universal proof and fixed-parameter scope][ordinary4].

**Every fixed width, including the binary case.** For every fixed $L\ge3$ and finite prime set $S$, endpoints passing all shifted individual $S$-tests while failing whole-window payment at **some prime $p<L$** number $\Theta_{L,S}(X^{\sigma_L})$. Here $\sigma_L=\max_{p<L}\sigma_p$ over primes, with $\sigma_2=\log_2((1+\sqrt5)/2)$ and $\sigma_p=\log_p((h+\sqrt{h^2+4p})/2)$ for odd $p=2h+1$. A stronger fixed-$p$ family also pays the full window at $S\setminus\{p\}$. The binary congruence injection matches an increase in carry count with the same increase in exact valuation, covering $L=3$. This concerns the small-prime failure budget; it supplies no growing-cutoff, all-prime governor or R4-endpoint conclusion. [General theorem and proof][ordinary5].

**An explicit growing cutoff.** Quantifying the injection's digit cost by $B\le M^2$ extends the argument to

$$
Y(X)=\max\left\{2,\left\lfloor\frac{\log\log X}{4\log16}\right\rfloor\right\},
$$

where logarithms are natural. For fixed $L\ge3$, let $R_L(X)$ count endpoints passing all shifted individual tests at primes $r\le Y(X)$ but failing window payment at some prime below $L$. For positive constants $K_L,A_L$, eventually

$$
K_LX^{\sigma_L}e^{-A_L\sqrt{\log X}}\le R_L(X)=O_L(X^{\sigma_L}).
$$

Hence $\log R_L(X)/\log X\to\sigma_L$: the count is $X^{\sigma_L+o(1)}$. The same logarithmic exponent holds with each endpoint's own cutoff $Y(n)$. This gives a growing-filter lower bound with an explicit loss, rather than a uniform positive $\Theta$-constant; primes above the cutoff and the all-prime/R4 existence problem remain uncontrolled. [Uniform modulus estimate and growing-cutoff theorem][ordinary6].

**Final linear-modulus refinement.** Subset sums of $M-1$ units cover every residue modulo $M$. This gives digit penalties $B=M$ for odd chosen primes and $B=3(M-1)$ for the binary case, hence $B\le3M$. The improved cutoff is

$$
\widetilde Y(X)=\max\left\{2,\left\lfloor\frac{\log\log X}{2\log16}\right\rfloor\right\}.
$$

The earlier denominator-$4\log16$ result remains valid and unchanged. For a prime $p<L$ attaining $\sigma_L$, the improved lower bound has loss $\exp(-3C_L\log(\lambda_p)\sqrt{\log X})$, where $C_L$ is a fixed forcing constant depending on $L$ and $\lambda_p=p^{\sigma_L}$. Thus the residual small-prime failure count retains logarithmic exponent $\sigma_L$ at this larger cutoff, also with $\widetilde Y(n)$. Neither a uniform positive $\Theta$-constant nor an all-prime governor/R4 endpoint is asserted. [Subset-sum proof and final cutoff refinement][ordinary7].

## The remaining common-u existence problem

The relevant [deep R4 reduction][r4] is an inductive extension: for $k\ge17$, a paid endpoint of width $k+1$ must lead to one of width $L=k+2$. Its admissible modulus has the form

$$
M=M_{L,s}=\frac{L!}{2^{s-1}}
\prod_{\substack{L/2<p\le L\\p\ \mathrm{prime}}}p.
$$

The full R4 admissibility assumptions supply small-prime payment. A sufficient missing construction for the checked balanced-semiprime route is **one common positive integer $u$**, with $N=Mu-1\ge L$, such that for **every** $c=1,\ldots,L$,

$$
\frac Mc\,u-1=p_cq_c,\qquad L<p_c<q_c\text{ prime},\qquad
1+\frac1{2c}<\frac{q_c}{p_c}<1+\frac1{2c-1}.
$$

All linear values must use the same $u$. This packet supplies no such common witness even for width 19, and no theorem producing them for the widths required by R4. Individual residue feasibility, finite-prime payment and the local carry formulas do not establish this joint existence statement. The new exact local tests permit wider ratio choices, but preserve that simultaneous requirement. The semiprime restriction is a sufficient strategy, not a proved characterization of every possible R4 endpoint.

The two constructive routes still need quantitative input: either simultaneous factorizations at one common $u$, or enough full governor runs to exceed the proved small-prime failure budget. No such input or unconditional Erdős396 endpoint-existence theorem is supplied here.
'''
text=body.strip()+'\n\n'+'\n'.join(refs)+'\n'
(O/'VERIFIED_RESULTS.md').write_text(text)
manifest={'schema_version':1,'prepared_by':'/root/github_status','prepared_at_utc':datetime.now(timezone.utc).isoformat(),
 'repository':'tharunekam/open-math-agents','baseline':'actual completed helper runs 1 through 6',
 'accepted_catalog_steps':catalog,'verified_helper_modules':helpers,'actual_helper_runs':runs,
 'counts':{'catalog_steps':8,'verified_helper_modules':12,'selected_helper_statements':19,'actual_successful_source_guard_reports':38},
 'composed_equivalence_status':'kernel_checked_run4_and_included',
 'prime_power_exclusion_and_count_status':'kernel_checked_run6_and_included',
 'ordinary_reviewed_results':ordinary,'ordinary_results_counted_as_formal':False,
 'ordinary_sharpness_addendum_status':'independent_universal_review_passed_and_separately_included',
 'fixed_finite_filter_addendum_status':'two_independent_universal_reviews_passed_and_separately_included',
 'general_width_finite_filter_addendum_status':'independent_universal_review_and_separate_binary_injection_review_passed',
 'growing_filter_addendum_status':'two_independent_exact_source_universal_reviews_passed_separately_included',
 'linear_modulus_refinement_status':'two_independent_exact_source_universal_reviews_passed_final_ordinary_refinement',
 'ordinary_reviewed_note_count':len(ordinary),
 'prior_published_baseline':{'commit':baseline_readback['commit'],
  'report_sha256':'7797e393eab63ad4c1d28dc03c94b880708f55e284d0bd58ca375265ff4b82b6',
  'sources_sha256':'a16ebc0c921df33cab9f395891f072c6260e005215d0e79713b9ca445de7035e',
  'all_catalog_and_formal_helper_records_unchanged':True,'ordinary_notes_before':3},
 'prior_four_note_checkpoint':{'commit':four_note_readback['commit'],
  'report_sha256':'b75b3048d3dcc33d37d4c199714ef3c9ad297c5084fa82b9a2c21f936d165154',
  'sources_sha256':'77d7f78385d537b9efbd4378a7cd43eefbe3e6b51a32000eff8e030ec4ace9c9',
  'all_catalog_and_formal_helper_records_unchanged':True,'ordinary_notes_before':4},
 'prior_six_note_checkpoint':{'commit':six_note_readback['commit'],
  'report_sha256':'d6ddfdb1fd6f220aa28849a96661b284d90347f311e5b95784c43166cfc4c511',
  'sources_sha256':'9d39a09bd1cb5db1492387a5cf142f151b11f66fe037cdd9b98a6c329f96d9d3',
  'all_catalog_and_formal_helper_records_unchanged':True,
  'all_six_prior_ordinary_note_records_unchanged':True,'ordinary_notes_before':6},
 'global_endpoint_existence_claimed':False,
 'document_sha256':sha(O/'VERIFIED_RESULTS.md'),'github_mutations':False}
(O/'VERIFIED_RESULTS_SOURCES.json').write_text(json.dumps(manifest,indent=2)+'\n')
visible_words=len(re.findall(r'\S+',body))
print(json.dumps({'document':str(O/'VERIFIED_RESULTS.md'),'sha256':sha(O/'VERIFIED_RESULTS.md'),
 'approximate_body_words':visible_words,'source_manifest':str(O/'VERIFIED_RESULTS_SOURCES.json'),
 'source_manifest_sha256':sha(O/'VERIFIED_RESULTS_SOURCES.json'),'counts':manifest['counts']},indent=2))
