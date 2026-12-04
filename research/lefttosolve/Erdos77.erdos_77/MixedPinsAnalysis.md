# Mixed pins, entropy, and the information missing from critical coverage

Date: 2026-12-04. Author: fleet subagent `prize_scout`.

This is a mathematical research note, not a Lean verification receipt. It does
not prove convergence or determine the value in `Erdos77.erdos_77`. Existing
Lean sources and checkpoints were not changed. No novelty claim is made.

## Findings

1. Weighted mixed pinning is governed by a fractional cover, or more generally
   by the mutual information between a uniform vertex and a pin pair covering
   it. This identifies an exact missing quantitative statement.
2. A finite grid example has full maximum-clique coverage in both colors and
   forbids every one-vertex extension **preserving its old edges**. Its optimal
   mixed-pin fractional cover and entropy cost can nevertheless be computed
   exactly and fail the strongest proposed compression bound.
3. There is also an exponential-order obstruction. For every fixed
   `0 < theta < 1/4`, a probabilistic construction gives balanced avoiders on
   `N ~ k 2^(k/2)/(e sqrt(2))` vertices with full `(k-1)`-clique coverage in
   both colors and nearly balanced degrees, but every mixed neighborhood of
   `s=floor(theta k)` pins per color has size at most `(1+o(1)) N/4^s`.
   Thus even arbitrary weights or encoders reveal at least `s log 4-o(1)`
   of information in natural-log units, whereas the proposed comparison would
   need about `(s/2) log 2`. These graphs are proved to admit a one-vertex
   extension and hence are **not** exact Ramsey-critical graphs.
4. The same exponential-order examples have only `exp(O(k))` monochromatic
   `(k-1)`-cliques, while their `theta k`-clique census is `exp(Theta(k^2))`.
   Consequently an upper bound at size `k-1`, together with vertex coverage,
   does not control the census at the proportional sizes used by sampling.
5. The proposed mixed-tuple recurrence is valid and its deletion error can be
   sharpened. Caro--Wei gives an unconditional mixed-degree lower bound, but
   its factor of order `1/k` is too weak for the proportional-scale criterion.

All logarithms below are natural. The probability estimates are proved below
from the stated local-lemma and Janson inequalities. Primary references for
those inequalities are listed at the end; the constructed application and
all structural conclusions here are derived in this note.

## 1. Exact weighted and entropic formulations

Let a red/blue coloring `G` on `N>0` vertices contain no monochromatic `K_k`.
For a red `s`-clique `S` and a blue `s`-clique `T`, put

\[
C(S,T)=N_R(S)\cap N_B(T),\qquad B=R(k-s,k-s)-1.
\]

For `1 <= s <= k-2`, each such set has cardinality at most `B`. If `S` and
`T` intersect, it is empty. Both conclusions use only clique extension and
the exact definition of the Ramsey number.

Assume every vertex is covered by at least one nonempty `C(S,T)`. This follows
from the verified critical coverage property: a vertex lies in a red and a
blue `(k-1)`-clique; remove that vertex and choose `s` pins in each clique.

Let `P` be the finite set of pin pairs. Define the fractional cover value

\[
\tau_s(G)=\min\left\{\sum_{p\in P}w_p:
 w_p\ge0,\quad \sum_{p:v\in C_p}w_p\ge1\ \text{for every }v\right\}.
\]

Summing the coverage constraints gives the exact comparison

\[
 N\le \tau_s(G) B. \tag{1}
\]

More generally, take a uniform vertex `V` and any conditional distribution of
a pin pair `P` such that `V in C_P` almost surely. Then

\[
 \log N=I(V;P)+H(V\mid P)\le I(V;P)+\log B. \tag{2}
\]

This formulation allows arbitrary correlated, vertex-dependent sampling of
the two pin cliques; it is not restricted to uniform or product weights.

Any fractional cover of total weight `tau` gives an encoder with
`I(V;P) <= log tau`. Indeed, set `mu(p)=w_p/tau` and
`q_v=sum_(p:v in C_p) mu(p) >= 1/tau`. Conditional on `V=v`, sample
`P` from `mu` restricted to the pairs covering `v`. Its relative entropy
from `mu` is `log(1/q_v)`. The identity

\[
 \mathbb E_V D(Q(\cdot\mid V)\|\mu)
   =I(V;P)+D(\operatorname{Law}(P)\|\mu)
\]

therefore proves the assertion. The entropy formulation may be stronger
than using the optimal fractional cover for a fixed uniform vertex law.

Conversely, if every mixed neighborhood has size at most `L`, then every
fractional cover and every such encoder satisfy

\[
 \tau_s(G)\ge N/L,\qquad I(V;P)\ge\log(N/L). \tag{3}
\]

Thus a uniform upper bound on mixed-neighborhood sizes obstructs **all**
weights and conditional sampling schemes of this form.

### A precise sufficient condition, not a theorem about critical graphs

For each `k`, let `G_k` be an actual critical avoider on `N_k=R(k,k)-1`
vertices. Write `f(k)=log(N_k)/k` for sufficiently large `k`. If for every
large `m` and every `k>m` there were an encoder using `s=k-m` pins per color
with

\[
 I(V;P)\le(1-m/k)\log N_k+\varepsilon_m m,
 \qquad \varepsilon_m\longrightarrow0, \tag{4}
\]

then (2) would give `f(k) <= f(m)+epsilon_m`. Taking a limsup in `k`, and
then a liminf in `m`, proves convergence of `f`. The same condition with
`log tau_(k-m)(G_k)` in place of `I(V;P)` is sufficient.

The quantifier **every k>m** matters. Control only for each fixed ratio `m/k`
does not automatically give (4), nor a Cauchy estimate. Also (4) would prove
existence, not by itself an explicit value of the limit.

## 2. Exact grid obstruction, including the scope of saturation

Put `h=k-1` and take `h` disjoint red cliques of size `h`; all edges between
different blocks are blue. Then `N=h^2`, and the largest clique in either
color has size `h`. Every vertex lies in a largest clique of each color.

There is no one-vertex extension **that preserves all old edges** and still
avoids monochromatic `K_k`. For a proposed new vertex `z`, either some old
block is entirely red-adjacent to `z`, giving a red `K_k`, or every block has
a blue neighbor of `z`. One such neighbor from each block, together with
`z`, gives a blue `K_k`.

This property is weaker than the universal hypothesis that **every graph on
N+1 vertices** contains a monochromatic `K_k`. The latter is what exact
Ramsey attainment supplies in the formal critical-cover theorem. It fails
for this grid when `k` is large: the elementary probabilistic exponential
lower bound for `R(k,k)` eventually exceeds `h^2+1`.
The distinction already appears at `k=3`: the grid has four vertices, while
a red 5-cycle with blue complementary edges is a five-vertex avoider.

For `1 <= s <= h-1`, a red `s`-clique `S` is in one block. If a blue pin
clique `T` meets that block, `C(S,T)` is empty. Otherwise

\[
 C(S,T)=\text{that block}\setminus S,\qquad |C(S,T)|=h-s.
\]

Every `(h-s)`-subset of a block occurs: choose `S` as its complement and
choose `T` from `s` other blocks. Consequently

\[
 \boxed{\tau_s(G)=\frac{h^2}{h-s}},\qquad
 \boxed{\inf I(V;P)=\log\frac{h^2}{h-s}}. \tag{5}
\]

For the upper bound on `tau`, give each `(h-s)`-subset of each block weight
`1/binom(h-1,s)` and select one pin-pair representation for each subset.
Each vertex has total coverage one, and the total weight is `h^2/(h-s)`.
Equation (3) gives the matching lower bound. For entropy equality, choose a
block uniformly, then an `(h-s)`-subset uniformly, then a vertex uniformly
in that subset. The resulting vertex is uniform on the whole graph and
its conditional entropy is exactly `log(h-s)`.

For fixed `s`, the left side in (5) is of order `k`, whereas
`N^(s/k)` tends to one. Thus even the stronger local extension obstruction
does not imply the strongest compression inequality without an error term.
This polynomial-order example does not refute a version allowing
`exp(o(k))` loss; Section 3 supplies an exponential-order obstruction to
that weaker version when only clique avoidance and coverage are assumed.

The near-maximum clique census is also explicit:

\[
 M_{R,h}=h,\qquad M_{B,h}=h^h.
\]

Hence local saturation and full coverage do not imply an `exp(O(k))` upper
bound on the `(k-1)`-clique census. This is `exp(Theta(k log k))`, not an
`exp(Theta(k^2))` counterexample at size `k-1`.

## 3. Exponential-order obstruction with full coverage and balanced degrees

### Proposition

Fix `0<theta<1/4`. For all sufficiently large integers `k`, there is a
red/blue coloring on

\[
 N=N_k\sim \frac{k}{e\sqrt2}\,2^{k/2}
\]

vertices, with `s=floor(theta k)` and `r=k-1`, having all these properties:

- It has no monochromatic `K_k`.
- Every vertex lies in an `r`-clique of each color.
- Every red degree is `(N-1)/2+O(N/k)`, and the same holds in blue.
- For all disjoint vertex sets `S,T` of size `s`, even without imposing the
  clique conditions, their mixed common neighborhood has size at most
  `(1+1/k)N4^(-s)`.
- Its total monochromatic `r`-clique count is at most `N exp(sqrt(k))`.
- In each color its `s`-clique count is at least
  `binom(N,s)2^(-binom(s,2))/2`, and hence is `exp(Theta(k^2))`.
- It admits a one-vertex extension preserving its old edges that still
  avoids monochromatic `K_k`. In particular it is not Ramsey-critical.

These statements are existential. No explicit finite graph or Lean
certificate for this probabilistic proposition is supplied here.

### 3.1 Choose the order and avoid both forbidden colors

Choose `N` as the least integer for which

\[
 \mu=\binom Nk2^{-\binom k2}\ge k.
\]

The relative change in the binomial coefficient at this scale is `1+o(1)`,
so `mu~k`. Stirling's formula, with `k^2/N -> 0`, gives the displayed
asymptotic formula for `N`.

Color every edge independently with probability `1/2` per color. For each
`k`-set and each color let its monochromatic-clique event be bad. There
are `2 binom(N,k)` such events, each of probability `p=2^(-binom(k,2))`.
An edge-variable dependency graph has maximum degree at most

\[
 d\le2\binom k2\binom{N-2}{k-2},\qquad
 dp=O(k^4\mu/N^2)=o(1).
\]

Use the local lemma with `x=(5/4)p`. For large `k`,
`x(1-x)^d >= p`. If `A` denotes avoidance of all bad events, the probability
form of the local lemma gives

\[
 \Pr(A)\ge(1-x)^{2\binom Nk}
       =\exp(-(5/2+o(1))k)\ge e^{-3k}. \tag{6}
\]

The probability lower bound, rather than positivity alone, will allow us
to impose the other properties simultaneously.

### 3.2 Every vertex is covered in each color

Fix a vertex `v` and one color. Let `X_v` count its monochromatic `r`-cliques.
Its mean is

\[
 \lambda=\binom{N-1}{k-2}2^{-\binom{k-1}{2}},\qquad
 \frac\lambda\mu=
 \frac{k(k-1)2^{k-1}}{N(N-k+1)}\longrightarrow e^2.
\]

Thus `lambda~e^2 k`. The following overlap estimate retains the fact that
the clique size grows with `k`; a fixed-size Poisson assertion is not used.

Let `Delta_off` be the ordered sum of joint probabilities for distinct
overlapping clique events in `X_v` that share an edge. If the two `r`-sets
intersect in `j` vertices, including `v`, write `t=r-j`. Then

\[
 \frac{\Delta_{\rm off}}\lambda
 =\sum_{t=1}^{r-2}T_t,\qquad
 T_t=\binom{r-1}{t}\binom{N-r}{t}
       2^{-t(2r-t-1)/2}. \tag{7}
\]

Split the sum into `t<=r/2` and `j=r-t<=r/2`, which cover all terms.
In the first range

\[
 T_t\le\left(rN2^{-3r/4+1/2}\right)^t,
 \qquad rN2^{-3r/4+1/2}=O(k^2 2^{-k/4}).
\]

In the second range, comparison with the expression for `lambda` gives

\[
 T_{r-j}\le\lambda
 \left(\frac{r^2}{N-r}2^{r/4}\right)^{j-1},
 \qquad \frac{r^2}{N-r}2^{r/4}=O(k2^{-k/4}).
\]

For the latter bound, use
`binom(N-r,r-j)/binom(N-1,r-1) <= (r/(N-r))^(j-1)` and
`binom(r-1,j-1) <= r^(j-1)`. Therefore the sum in (7) is
`O(k^2 2^(-k/4))`, and `Delta_off=O(k^3 2^(-k/4))=o(1)`.

Janson's lower-tail inequality with its diagonal-inclusive parameter
`Delta_bar=lambda+Delta_off`, and with deviation `lambda`, now yields

\[
 \Pr(X_v=0)
 \le\exp\!\left(-\frac{\lambda^2}{2(\lambda+\Delta_{\rm off})}\right)
 =\exp(-(e^2/2+o(1))k).
\]

A union bound over vertices and colors gives

\[
 \Pr(\text{some vertex lacks one of the two covers})
 \le \exp(-(e^2/2-(\log2)/2+o(1))k)
 \le e^{-3.2k}. \tag{8}
\]

Here `e^2/2-(log 2)/2 > 3.34`. Dividing by (6), the conditional failure
probability given `A` tends to zero exponentially.

### 3.3 Uniform mixed codegrees and balanced degrees

For fixed disjoint `s`-sets `S,T`, their mixed common-neighborhood size is
exactly a binomial random variable

\[
 Z_{S,T}\sim\operatorname{Bin}(N-2s,4^{-s}).
\]

Different vertices outside the pins use disjoint sets of edge variables.
Moreover

\[
 N4^{-s}=\exp(((1/2-2\theta)\log2+o(1))k),
\]

which is exponentially large because `theta<1/4`. The elementary Chernoff
bound and a union bound over at most `N^(2s)` choices give

\[
 \Pr\left(\exists S,T:\ Z_{S,T}>(1+1/k)N4^{-s}\right)
 \le\exp\left(O(k^2)-\Omega(N4^{-s}/k^2)\right)
 =\exp(-\exp(\Omega(k))). \tag{9}
\]

The Chernoff estimate here follows directly from the binomial exponential
moment and `Pr(Z>(1+u)EZ) <= exp(-u^2 EZ/3)` for `0<u<=1`.
The difference between `N` and `N-2s` only makes the displayed threshold
larger; the same conclusion follows using `u=1/(2k)` for large `k`.

The same bound for vertex degrees, followed by a union bound over vertices,
gives failure probability `exp(-Omega(N/k^2))` for the claimed degree
balance. Both failure probabilities remain negligible after conditioning
on `A`, by (6).

### 3.4 A small near-maximum census under the avoidance conditioning

We use a standard conditional consequence of the local lemma, with a proof
to specify the conditioning. Under its hypotheses,

\[
 \Pr(A_i\mid \bigcap_{j\in J}\overline A_j)\le x_i
 \quad(i\notin J). \tag{10}
\]

Prove this by induction on `|J|`: split `J` into neighbors and nonneighbors
of `i`; independence removes the nonneighbors from the numerator, and the
induction hypothesis bounds the successive denominator factors below by
`1-x_j`. The local-lemma hypothesis completes the induction.

Consequently any event `E` determined by a set of edge variables satisfies

\[
 \Pr(E\mid A)\le
 \Pr(E)\prod_{i\in\Gamma(E)}(1-x_i)^{-1}, \tag{11}
\]

where `Gamma(E)` consists of bad events sharing an edge variable with `E`.
Indeed, first condition on avoiding its nonneighbors, which is independent
of `E`; then (10) bounds the conditional probability of avoiding its
neighbors below by the product in (11).

For a specified monochromatic `r`-clique, the number of these neighbors is
at most `2 binom(r,2) binom(N-2,k-2)`. Its product correction in (11) is
`exp(O(k^4 mu/N^2))=1+o(1)`, uniformly over the clique. Hence for the total
monochromatic `r`-clique count `M_r`,

\[
 \mathbb E(M_r\mid A)
 \le(1+o(1))\,2\binom Nr2^{-\binom r2}
 =(2e^2+o(1))N.
\]

Conditional Markov gives

\[
 \Pr(M_r>N e^{\sqrt k}\mid A)=O(e^{-\sqrt k})=o(1). \tag{12}
\]

### 3.5 The smaller clique census is nevertheless quadratic in its logarithm

Let `Y_s` count red `s`-cliques, and put
`nu=binom(N,s)2^(-binom(s,2))`. Directly,

\[
 \log\nu=\frac{\theta(1-\theta)\log2}{2}k^2+O(k\log k). \tag{13}
\]

For its Janson parameter, a uniform overlap bound gives

\[
 \frac{\overline\Delta_s}{\nu^2}
 \le\nu^{-1}+\sum_{j=2}^{s-1}
       \binom sj\left(\frac{s}{N-s}\right)^j2^{\binom j2}
 \le\nu^{-1}+\sum_{j=2}^{s-1}u^j,
 \qquad u=\frac{s^2}{N-s}2^{s/2}=\exp(-\Omega(k)).
\]

Thus `Delta_bar_s/nu^2=exp(-Omega(k))`. Janson with deviation `nu/2`
implies `Pr(Y_s<nu/2)=exp(-exp(Omega(k)))`. The identical calculation holds
in blue, and conditioning on `A` preserves the negligible failure bound.

Equations (8)--(12), the degree estimate, and this lower-tail estimate have
total conditional failure probability `o(1)`. They therefore hold
simultaneously in some graph satisfying `A` for every large `k`.

### 3.6 The example is proved extendable, not maximum-order critical

For any `(k,k)`-avoider, a new vertex can be added by choosing its red-neighbor
set `U`. Such an extension is forbidden precisely when `U` contains a red
`r`-clique or its complement contains a blue `r`-clique. Choose `U` by fair
independent bits. A union bound shows that

\[
 M_{R,r}+M_{B,r}<2^r \quad\Longrightarrow\quad
 \text{some one-vertex extension still avoids }K_k. \tag{14}
\]

Our constructed graph satisfies this strict inequality, since

\[
 \log(N e^{\sqrt k})=(\log2)k/2+o(k)<(k-1)\log2.
\]

This proves the final assertion of the proposition. In the other direction,
any graph that forbids all one-vertex extensions preserving its old edges
must have `M_(R,r)+M_(B,r) >= 2^r`. This is a census **lower bound**, not the
upper bound needed by the proposed amplification argument.

### 3.7 Consequences for the proposed strategy

For these examples, (3) and (9) give

\[
 \tau_s(G)\ge\frac{4^s}{1+1/k},\qquad
 \inf I(V;P)\ge s\log4-\log(1+1/k). \tag{15}
\]

But `(s/k) log N=(s/2) log 2+o(k)`. The gap in (15) is
`(3s/2)log 2-o(k)`, a positive linear multiple of `k`. Hence clique avoidance,
full vertex coverage in both maximum-clique families, balanced degrees,
and even an `exp(O(k))` near-maximum census do **not** imply the required
entropy compression up to `exp(o(k))` loss.

The census separation is stronger than just a large count. At most
`binom(r,s)M_r <= 2^r N exp(sqrt(k))=exp(O(k))` monochromatic `s`-cliques
can be contained in monochromatic `r`-cliques. By (13), almost all the
`exp(Theta(k^2))` smaller cliques fail to extend to size `r`, even though
**every vertex** belongs to a maximum clique of each color.

This does not settle any proposed upper bound on the near-maximum census
of **exact** critical graphs. It isolates two genuinely additional needs:
information from maximum possible order, and a quantitative extension or
counting theorem at the actual smaller clique size being sampled.

## 4. The mixed-tuple recurrence and its degree input

This section verifies the parent's proposed finite recurrence and sharpens
its deletion term. Let `q>=1`, `1<=s<=k-2`, and

\[
 A=R(s,k)-1,\qquad B=R(k-s,k-s)-1.
\]

For an ordered `q`-tuple `X`, repetitions allowed, write `R_X,B_X` for its
common red and blue neighborhoods, and `F_X,H_X` for the counts of red
`s`-cliques in `R_X` and blue `s`-cliques in `B_X`, respectively. Deletion
gives `F_X >= |R_X|-A` and `H_X >= |B_X|-A`. Nonnegativity implies

\[
 F_XH_X\ge |R_X||B_X|-A(|R_X|+|B_X|). \tag{16}
\]

If either neighborhood size is below `A`, the right side is nonpositive;
otherwise multiply the two deletion bounds and drop the positive `A^2`.

The two exact incidence identities are

\[
 \sum_XF_XH_X=\sum_{S\in\mathcal R_s,T\in\mathcal B_s}|C(S,T)|^q,
\]

\[
 \sum_X|R_X||B_X|
   =\sum_{v,w}|N_R(v)\cap N_B(w)|^q. \tag{17}
\]

Let `D=sum_v d_R(v)d_B(v)`. The first moment of the `N^2` mixed codegrees
in (17) is exactly `D`. Power-mean convexity yields

\[
 N^2(D/N^2)^q
 \le A\sum_v(d_R(v)^q+d_B(v)^q)+M_{R,s}M_{B,s}B^q.
\]

Since `d_R+d_B=N-1` and `q>=1`, the degree sum is at most `N(N-1)^q`.
We have proved

\[
 \boxed{N^2(D/N^2)^q\le A N(N-1)^q+M_{R,s}M_{B,s}B^q.} \tag{18}
\]

For `N>0` and any lower bound `D>=delta N^3`, this becomes

\[
 \boxed{N\delta^q\le
 A(1-1/N)^q+\frac{M_{R,s}M_{B,s}}N(B/N)^q.} \tag{19}
\]

The two incidence identities remain valid at `q=0`, with the usual
`0^0=1`, but the sharpened deletion estimate uses `q>=1`: for an empty
tuple both common neighborhoods equal the entire vertex set. At `q=0` the
unsharpened bound is `N^2 <= 2AN+M_(R,s)M_(B,s)`.

### A Caro--Wei lower bound, proved directly

Put `r=k-1`. Choosing the vertices that precede all their neighbors in a
uniform random ordering produces an independent set. Its expectation is
`sum_v 1/(d_R(v)+1)`, so this sum is at most `r`. Apply the same argument
in blue. Since

\[
 \frac1{d_R(v)+1}+\frac1{d_B(v)+1}
   =\frac{N+1}{d_R(v)d_B(v)+N},
\]

Cauchy--Schwarz gives

\[
 \boxed{D\ge N^2\left(\frac{N+1}{2r}-1\right).} \tag{20}
\]

The bound is valid when its right side is negative too; use the maximum
with zero if a positive power of a numeric lower bound is desired. When
`N` is exponential in `k`, it supplies `delta=(1+o(1))/(2k)`, not a positive
constant independent of `k`. At `s=1,q=1`, (18) and (20) recover only a
polynomial-factor consecutive Ramsey comparison.

### Leading proportional-scale test

Suppose `log N=ck+o(k)`, `s=theta k+o(k)`, `q=tk+o(k)`,
`log A<=ak+o(k)`, `log B<=bk+o(k)`, and `delta` is a fixed positive lower
bound. With the trivial pair census `M_(R,s)M_(B,s)<=N^(2s)`, (19) gives a
contradiction if both

\[
 t\log(1/\delta)<c-a,\qquad t(c-b)>2\theta c.
\]

Equivalently the sufficient criterion is

\[
 \boxed{(c-a)(c-b)>2\theta c\log(1/\delta).} \tag{21}
\]

The unconditional input (20) has `log(1/delta)~log k`. With fixed
`theta>0`, bounded exponential rates cannot satisfy this criterion. Even
under ideal degree balance, `delta` can approach at most `1/4`, so the
right side has coefficient `4 theta c log 2`.

This is an actual smaller-diagonal interface, because `b` comes from
`R(k-s,k-s)`, rather than an off-diagonal number. It can constrain a
sufficiently abrupt drop. For example, writing
`b=(1-theta)d` and using the classical entropy upper bound
`a=g(theta)=(1+theta)log(1+theta)-theta log theta`, failure of (21) with
`delta=1/4` implies, whenever the positive-gap case applies,

\[
 d\ge\frac{c}{1-\theta}
   -\frac{4\theta c\log2}{(1-\theta)(c-g(\theta))}.
\]

For small `theta` this is `d>=c-theta(4 log 2-c)+o(theta)`. No argument in
this note upgrades that drop bound to the uniform comparison (4). The
exponential-order examples above explain why the available coverage,
balanced-degree and census facts do not supply the missing compression.

## 5. What remains unproved

The exact Ramsey-threshold hypothesis is much stronger than all the local
properties used in the counterexamples. A successful continuation would
need to use it in a quantitatively new way, for example to produce
exceptionally large mixed neighborhoods, a small weighted cover, or a
clique-extension/counting theorem at a proportional smaller scale.

No such statement is proved here. In particular:

- No upper bound `exp(O(k))` or `exp(o(k^2))` for the near-maximum clique
  census of exact critical graphs is asserted.
- No example with `exp(Theta(k^2))` many `(k-1)`-cliques satisfying both-color
  avoidance and exact criticality is constructed.
- The random examples disprove deductions from weaker premises, not any
  conjecture about the actual Ramsey growth limit.

## Primary references checked

1. Robin A. Moser and Gabor Tardos, *A constructive proof of the general
   Lovasz Local Lemma*, May 2009, Theorem 1.1. The theorem explicitly gives
   the product lower bound on the probability of avoiding all bad events.
   https://www.renyi.hu/~tardos/moser.pdf
2. Simon Griffiths and Leticia Mattos, *Clique packings in random graphs*,
   Combinatorica 45, article 63 (2025), Theorem 2.6. The stated Janson form
   uses the ordered diagonal-inclusive overlap sum and bounds a lower-tail
   deviation `t` by `exp(-t^2/(2 Delta_bar))`. That is the form used here;
   no sharper zero-count inequality is needed.
   https://link.springer.com/article/10.1007/s00493-025-00188-6

The references verify the probabilistic tools. They are not cited as proving
the combined construction or as establishing novelty of these observations.

## Independent mathematical review

Fleet subagent `pr_audit` independently checked Section 3 on 2026-12-04 and
reported no gap in the stated LLL/Janson application. The review checked the
ratio `lambda/mu -> e^2`, the exact overlap exponent in `T_t`, both ranges in
the estimate `Delta_off=O(k^3 2^(-k/4))`, the probability margin after
conditioning, the conditional local-lemma clique estimate, the proportional
`s`-clique lower tail, and the strict extendability criterion. This is an
informal independent mathematical review, not a Lean certificate.
