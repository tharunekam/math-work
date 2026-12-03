# A quantitative ordinary proof of the Erdős 743 H2 matching obligation

Status: independent mathematical derivation and review draft, **not Lean checked**. This is a target-specific continuation of the committed w02 factor-pool research. It makes no novelty, publication-eligibility, official-check, or target-closure claim. No pending external proof was fetched or changed in this session. The historical review records an external pending exact proof; that history is not refreshed here because the current scope is exclusively `tharunekam/open-math-agents`.

## Exact target and existing formal dependency

The target is

`Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H2`.

Its exact declaration is `OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1.H2`, lines 52–73 of:

- Owned repository commit: `528f38f78a24a16b211dc1bb4b27fe3e1b376221`.
- Path: `reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean`.
- Git blob: `66668b714da69477fcc672afcba8906d04f32be6`.
- Source: https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean

The local matching input is the existing factor and matching-pool theorem reviewed in:

- https://github.com/tharunekam/open-math-agents/blob/5819fbacc7926a631dbf771c80e0a55a69333c45/research/math-fleet/workers/w02/runs/20261130T002805Z/review/factor-bridge-independent-review.json
- Composed proof path `research/math-fleet/workers/w02/runs/20261130T002805Z/verification/FactorRelationBridgeCheck.lean`.
- Composed proof SHA256 `f5a5241901ed106146ae4593b237428bb80ed0c15ea683effc9e7a0b4172b7bf`.

That report records kernel checking, original-statement guards and standard axioms for the helper. It does not check this new argument or H2. The earlier integration map explicitly left the large-cut and global-scheduling bridges open. This note supplies an ordinary proof of those bridges and states their exact target interfaces.

## 1. Quantifiers and constants

Fix a real number `0 < μ ≤ 1`. Choose

\[
q=\frac{\mu^4}{65536}.
\]

For any real `0 < p < q`, choose

\[
d=\frac{\mu^2p}{4096}>0.
\]

Take a natural `n` sufficiently large that

\[
n\ge 2,\qquad \mu pn/2\ge16,\qquad \log n\ge8/\mu.
\]

These conditions hold eventually; for example, any natural threshold at least `2`, `32/(μp)` and `exp(8/μ)` works. No threshold depends on `C`, `host`, `D`, or `A`.

Set

\[
m=pn/2,\qquad W=dn/\log n,\qquad
h=\mu m/8,\qquad B=\mu^2m/128,
\qquad K=\lceil\mu m/2\rceil.
\]

Here `K` is a positive integer; all other displayed constants are real. The chosen bounds imply

\[
0<p<\mu/8192\le1/8192<1/8,
\qquad 0<W\le\mu^3m/16384,
\]

because `W/m = μ²/(2048 log n)`. Also

\[
\mu m/2\le K\le\mu m/2+1\le9\mu m/16.
\]

The case `μ=1` is included without modification.

## 2. Exact finite local graph

Write `S = {2,…,n}`, the finite subtype in the source. For host `u ∈ Fin n`, let

\[
L_u=\coprod_{k\in S}\{x\in O_k:\operatorname{host}(k,x)=u\},
\quad O_k=\{x\in\operatorname{Fin}(k):x\notin C_k\},
\quad R_u=D_u.
\]

Elements of `L_u` are actual leaf tokens, retaining both their guest `k` and original omitted vertex `x`. Let `λ:L_u→S` be the guest label. The first source estimate gives

\[
|L_u|=\sum_kw(u,k)=|D_u|=|R_u|=:M_u.
\]

The initial edge relation is `token ~ y` iff `y ∈ A_(λ token)`. A history records the destinations `U_k` already used by each guest. The residual relation adds `y ∉ U_(λ token)`. This is a simple relation on actual token/destination pairs, so the injective endpoint requirement of the existing factor helper is satisfied by the edge subtype.

For clarity, the nine conjuncts in the exact source are labeled H1–H9 here. These local labels do not rename or modify the repository's theorem declarations.

| Source hypothesis | Exact content, with real casts suppressed | Use in this proof |
| --- | --- | --- |
| H1 | `Σ_k w(u,k)=card(D_u)` | Balance of the actual token and destination types |
| H2 | `abs(card(D_u)−m)≤pm` | Positive side size, variance, and factor capacity |
| H3 | `w(u,k)≤W` | Same-label pair count and one-stage damage cap |
| H4 | `w(u,k)>0 ⇒ abs(card(D_u∩A_k)−μm)≤pμm` | Initial left degree and variance |
| H5 | `y∈D_u ⇒ abs(Σ_(k:y∈A_k)w(u,k)−μm)≤pμm` | Initial right degree and total column credit |
| H6 | `k≠l`, both active `⇒ abs(card(D_u∩A_k∩A_l)−μ²m)≤pμ²m` | Different-label codegree in the second moment |
| H7 | `u≠v ⇒ card(D_u∩D_v)≤2p²n` | Future-host row credit |
| H8 | `Σ_u w(u,k)≤pn/μ` | Sum of row credits |
| H9 | `y∈A_k ⇒ Σ_(u:y∈D_u)w(u,k)≤10p²n/μ` | Sum of column credits; its premise is retained |

For a fixed host, abbreviate `M=M_u`. Hypotheses H1–H6 have the following exact implications:

1. `M∈[(1−p)m,(1+p)m]`.
2. Every label fiber has at most `W` tokens, by `w(u,k)≤W`.
3. Every initial left degree is between `(1−p)μm` and `(1+p)μm`; existence of the token supplies `w(u,k)>0`.
4. Every initial right degree is between these same bounds, because its degree is exactly `Σ_(k:y∈A_k) w(u,k)`.
5. For different labels, the common-neighbor count is at most `(1+p)μ²m`. The source gives a two-sided estimate, but only its upper side is needed below.

Hypotheses H7–H9 are used in the scheduling argument, not silently replaced by a local Hall condition.

## 3. A second-moment bound with all same-label exceptions counted

For a subset `X⊆L_u` of size `s`, put

\[
d_X(y)=|\{x\in X:x\sim y\}|,\qquad y\in R_u.
\]

The number of ordered pairs `(x,x')∈X²` with the same guest label, including the diagonal, is

\[
E_X=\sum_k|X\cap\lambda^{-1}(k)|^2\le Ws.
\]

For such a pair the common-neighbor count is bounded by a row degree, hence by `(1+p)μm`. For all other ordered pairs, use the distinct-guest codegree estimate. Therefore

\[
\sum_{y\in R_u}d_X(y)^2
\le (1+p)\mu^2m s^2+(1+p)\mu mWs.
\]

This bound deliberately overcounts the same-label contribution; it never applies the different-label hypothesis to equal labels. Also

\[
\sum_yd_X(y)\ge(1-p)\mu ms,
\qquad M\le(1+p)m.
\]

Expanding the square gives

\[
\begin{aligned}
\sum_y(d_X(y)-\mu s)^2
&=\sum_yd_X(y)^2-2\mu s\sum_yd_X(y)+M\mu^2s^2\\
&\le4p\mu^2ms^2+(1+p)\mu mWs.
\end{aligned}
\tag{V}
\]

For any `Y⊆R_u`, `t=|Y|`, Cauchy–Schwarz now yields

\[
|e(X,Y)-\mu st|^2
\le t\bigl(4p\mu^2ms^2+(1+p)\mu mWs\bigr).
\tag{D}
\]

If `s,t>h=μm/8`, divide by `(st)²` and use the constants from §1:

\[
\begin{aligned}
\frac{|e(X,Y)-\mu st|^2}{s^2t^2}
&\le \frac{4p\mu^2m}{t}+\frac{(1+p)\mu mW}{st}\\
&\le32p\mu+\frac{64(1+p)W}{\mu m}\\
&\le\frac{\mu^2}{256}+\frac{\mu^2}{128}
\le\frac{\mu^2}{64}.
\end{aligned}
\]

Consequently every such initial cut satisfies

\[
e(X,Y)\ge\frac78\mu st.
\tag{L}
\]

This is the previously missing large-cut implication of the degree, codegree and label-fiber estimates.

## 4. A robust factor and a local matching distribution

Suppose a history has deleted at most `B` neighbors from each left and each right vertex at this host. The residual minimum degree is at least

\[
\delta=(1-p)\mu m-B.
\]

For any cut, its number of deleted edges is at most `B min(s,t)`. Thus (L), for `s,t>h`, implies

\[
e_{\rm res}(X,Y)
\ge\left(\frac78\mu-\frac Bh\right)st
=\frac{13}{16}\mu st.
\tag{R}
\]

The following two numerical bounds hold:

\[
K+h\le\frac{11}{16}\mu m\le\delta,
\qquad K\le\frac{13}{16}\mu M.
\tag{C}
\]

For the first, `p≤1/8`, `μ≤1`, and `B≤μm/128` give `δ≥111μm/128>88μm/128`. For the second, `M≥7m/8` gives `(13/16)μM≥91μm/128`, whereas `K≤72μm/128`.

We verify every cut condition for a `K`-factor. For `X⊆L_u`, `Y⊆R_u`, of sizes `s,t`, it is enough that

\[
e_{\rm res}(X,Y)\ge K(s+t-M).
\tag{F}
\]

If `s+t≤M`, the right side is nonpositive. Otherwise:

- If `s≤h`, each left vertex of `X` has at least `δ−(M−t)≥K` residual neighbors in `Y`, since `M−t<s≤h`. Hence `e_res≥Ks≥K(s+t−M)`.
- If `t≤h`, use the symmetric right-degree argument.
- If `s,t>h`, (R) and (C) give `e_res≥(K/M)st`. Since `(M−s)(M−t)≥0`, one has `st≥M(s+t−M)`, proving (F).

Here `M>0` follows from `M≥(1−p)m` and `m>0`. This proves exactly the all-cut premise required by the existing factor helper, with `Y=R_u\V` in its original formulation.

The helper supplies a finite pool of `K` distinct perfect matchings whose edge sets are pairwise disjoint. Uniform sampling from that **subpool**, not from all perfect matchings, has edge marginals at most

\[
\beta:=\frac1K\le\frac{2}{\mu m}=\frac4{\mu pn}.
\]

For subsequent upper bounds, use the constant `β₀=4/(μpn)`. A union bound over the actual `w(u,k)` tokens of guest `k` shows that the probability that guest `k` uses a fixed destination `y` at host `u` is at most `β₀ w(u,k)` (and is zero unless `y∈D_u∩A_k`). No independence of matching edges is assumed.

## 5. Future-host damage tests and deterministic credit bounds

Process hosts in their natural order `0,…,n−1`. There are two families of tests, each indexed by a future host `v`:

- Row test `(v,k)`: the number of already used guest-`k` destinations lying in `D_v∩A_k`.
- Column test `(v,y)`, for `y∈D_v`: `Σ_k w(v,k) 1[y∈A_k∩U_k]`.

For convenience include every pair `(v,y)∈(Fin n)²`, assigning zero load and credit when `y∉D_v`. With all `(v,k)` tests there are

\[
N=n|S|+n^2=2n^2-n\le2n^2
\]

tests. In particular `N≥1`.

**Freeze a test after its own host is processed.** A test at `v` receives increments only from stages `u<v`; its load after those stages is exactly the damage in the local graph when `v` is reached. Set its increment and credit to zero for `u≥v`. This is necessary: the source overlap estimate only holds for distinct hosts.

At any good history, choose uniformly from the local subpool. For a row test `(v,k)` with `u<v`, its increment is at most `w(u,k)≤W`, and its conditional expectation is at most the deterministic credit

\[
a_{u,(v,k)}=\beta_0w(u,k)|D_u\cap D_v|.
\]

By the distinct-host overlap bound and the total guest-weight bound,

\[
\sum_u a_{u,(v,k)}
\le\beta_0(2p^2n)(pn/\mu)
=8p^2n/\mu^2.
\tag{AR}
\]

For a column test `(v,y)` with `y∈D_v` and `u<v`, only one token can use destination `y` in the chosen perfect matching. If its guest is `k`, the added column weight is at most `w(v,k)≤W`. Since residual legality excludes an already used guest destination, this update agrees with the change in the actual weighted indicator. Its conditional expectation is at most

\[
a_{u,(v,y)}
=\beta_0\,1[y\in D_u]
\sum_{k:y\in A_k}w(v,k)w(u,k).
\]

Interchanging the finite sums, applying the ninth source hypothesis only to the guests satisfying its premise `y∈A_k`, and then the upper initial right-degree bound at `v`, gives

\[
\begin{aligned}
\sum_u a_{u,(v,y)}
&\le\beta_0\frac{10p^2n}{\mu}
       \sum_{k:y\in A_k}w(v,k)\\
&\le\beta_0\frac{10p^2n}{\mu}(1+p)\mu m\\
&=20(1+p)p^2n/\mu\\
&\le25p^2n/\mu^2.
\end{aligned}
\tag{AC}
\]

The last inequality uses `p≤1/4` and `μ≤1`. Thus every test has nonnegative deterministic total credit at most

\[
A=25p^2n/\mu^2,
\]

and every actual one-stage increment lies in `[0,W]`.

## 6. A finite exponential-potential selection argument

For each test `t`, let `L_t` be its cumulative actual load and `A_t` its cumulative deterministic credit from the stages already processed. Define

\[
\Phi=\sum_t\exp((L_t-2A_t)/W).
\]

Initially `Φ=N`. Suppose `Φ≤N` at a stage. For every test,

\[
L_t\le2A_t+W\log N
\le 2A+W\log(2n^2).
\tag{P}
\]

The right side is strictly below the allowed deletion budget `B`. Indeed `n≥2` implies `log(2n²)≤3 log n`, so

\[
\begin{aligned}
2A+W\log(2n^2)
&\le50p^2n/\mu^2+3dn\\
&<\left(\frac{50}{65536}+\frac3{4096}\right)\mu^2pn\\
&=\frac{98}{65536}\mu^2pn
=\frac{49}{128}B
<B.
\end{aligned}
\tag{B}
\]

Thus at the current host both kinds of vertex deletion are at most `B`. The local subpool from §4 exists, establishing that the next stage has a nonempty finite option set. This proves the needed induction premise without assuming a successful schedule in advance.

For a fixed test, let `c∈[0,W]` be its increment under the randomly sampled option, and `a≥0` its deterministic stage credit. The already proved conditional first-moment bound says `E c≤a`. The elementary convexity bound

\[
e^z\le1+2z\quad(0\le z\le1)
\]

(from the chord between `0` and `1`, using `e<3`) gives

\[
\mathbb E\exp((c-2a)/W)
\le e^{-2a/W}(1+2a/W)\le1,
\]

where the final inequality is `1+x≤e^x` for `x≥0`. Multiplying by the current positive test weight and summing over tests yields `E Φ_next≤Φ`. Finite averaging therefore supplies an option with `Φ_next≤Φ≤N`.

Choose that option, update the actual used sets, and continue. Finite induction through the `n` hosts constructs a complete legal schedule. The argument permits the subpool to depend on the entire current history. It uses neither independent edges inside a matching nor a fixed distribution across rounds.

## 7. Exact reconstruction of H2

For each omitted leaf `x` of guest `k`, let `g_k(x)` be the destination assigned to the unique token `(k,x)` at host `host(k,x)`.

Residual legality gives `g_k(x)∈D_(host(k,x))∩A_k`.

For injectivity within guest `k`, suppose two omitted leaves have the same destination. If their hosts agree, injectivity of that host's perfect matching identifies their actual tokens, and hence the leaves. If their hosts differ, the later assignment was forbidden from using every destination previously used by guest `k`, a contradiction. Thus each `g_k` is an embedding of exactly the source's omitted-vertex subtype into `Fin n`.

Finally, if two arbitrary guest tokens have equal hosts and equal destinations, they are equal by local matching injectivity; in particular their guest labels are equal. This proves precisely the final implication of H2. The argument proves a stronger same-host token-uniqueness fact, but does not introduce any extra premise into H2.

No tree structure, parent embedding, loop exclusion, host orientation, core freshness, or omitted-leaf degree property was used. Those hypotheses belong elsewhere in the parent reduction.

## 8. Formalization handoff and limits

This ordinary proof closes the mathematical integration route at the exact H2 statement, assuming the mathematically established finite-factor and decomposition theorem underlying the already reviewed helper. It is not a claim that a new Lean file elaborates or that H2 has been accepted.

An implementation can proceed in these genuinely target-connected units:

1. Exact sigma/fiber degree and codegree identities for the leaf-token graph.
2. The second-moment inequality (V), Cauchy–Schwarz bound (D), and robust cut theorem (F), feeding the existing checked factor-pool helper.
3. The finite state-dependent potential-selection lemma, instantiated with the frozen row and column tests and credits (AR)/(AC).
4. Eventual parameter bounds and the final guest-wise embeddings.

The central new review obligations are the same-label second moment, the frozen-test semantics, and the circularity-free potential induction. A second reviewer should check those and the constants against the immutable exact H2 source before any formal implementation or checkpoint describes this as independently reviewed.

All references fetched for this note were inside `tharunekam/open-math-agents`. No remote write, exact-target lease, external claim, new Lean compilation, official checker invocation, PR, or acceptance occurred in this audit.

## 9. Exact helper interface and arithmetic evidence

The actual committed statement of `FleetFactorBridge.exists_matching_pool_of_cut` was read, not inferred solely from its review report. Its required data are:

- `X`, `Y`, `E` with finite enumerations, and `Nonempty X`.
- Endpoint maps `left:E→X`, `right:E→Y` whose paired map is injective.
- A positive natural `K`, equal side cardinalities, and for every `S⊆X`, `V⊆Y`,
  `K |S| ≤ K |V| + |{e:left e∈S, right e∉V}|`.

It returns a finite set `P` of equivalences `X≃Y`, with `P.card=K`, `P.Nonempty`, every chosen endpoint pair witnessed by an original edge, and at most one pool member using any fixed pair `(x,y)`. In particular two distinct members cannot share an edge. Its final conclusion directly bounds the uniform edge frequency by `1/K`.

For this target use `X=L_u`, `Y=R_u`, and the subtype of `X×Y` satisfying the residual legality predicate as `E`. Classical finite instances give all three enumerations. Subtype equality proves endpoint injectivity. H1 gives balance. H2 and `m>0` give `M>0`, hence `Nonempty X`. The parameter choice gives `K>0`.

To translate (F) to the helper's natural cut statement, take `Y_cut=R_u\V` and use the exact partition identity `|Y_cut|+|V|=M`. Rearranging (F) then gives `K|S|≤K|V|+e_res(S,Y_cut)`. All terms in this last inequality are natural cardinalities; casting back does not require treating truncated natural subtraction as real subtraction.

The copied local source artifacts were checked byte-for-byte:

- `TargetReduction.lean`: 12,022 bytes, Git blob `66668b714da69477fcc672afcba8906d04f32be6`, SHA256 `c48dd0360c7c6aa379fc0ce1ba091437ce5b97e0afbf563721346a3229f00328`.
- `FactorRelationBridgeCheck.lean`: 22,487 bytes, Git blob `8e0bb295a8eaffa2b6330f5c8b555d0427422a0b`, SHA256 `f5a5241901ed106146ae4593b237428bb80ed0c15ea683effc9e7a0b4172b7bf`.

`check_h2_bounds.py` executed successfully and recorded fourteen exact rational coefficient identities in `H2_BOUND_CHECKS.json`, including the positive minimum-degree slack `23/128`, factor-capacity slack `19/128`, and total-load ratio `49/128` of the permitted budget. These checks support arithmetic review; they are not a proof of the universal graph theorem or a Lean verdict.
