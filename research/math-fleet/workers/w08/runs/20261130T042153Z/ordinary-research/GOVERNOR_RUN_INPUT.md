# Governor runs: the established input, the missing correlation, and a CRT density obstruction

Research scope: the selected repository `tharunekam/open-math-agents`, the
primary papers linked below, and independent ordinary mathematical deductions.
No new Lean compilation, catalog closure, or priority claim is made here.

Write `C(n) = binomial(2n,n)` and `V_p(n) = v_p(C(n))`. Fix a width `L ≥ 1`.
Let

\[
G_L(X)=\#\{L\le n\le X:\ (n-j)\mid C(n-j)\text{ for every }0\le j<L\},
\]

and let `W_L(X)` count the endpoints in the same interval for which
`∏_{j<L}(n-j) | C(n)`.

## 1. The exact sufficient growth condition

The independently reviewed `GOVERNOR_TRANSFER.md` proves

\[
W_L(X)\ge G_L(X)-E_L(X),\qquad
E_L(X)\le C_L X^{1-\theta_L},\qquad
\theta_L=\frac{\log(6/5)}{\log(2\max(2,L-1))}>0,
\tag{1}
\]

with an exact computable integer `E_L(X)` and an explicit constant `C_L`.
Consequently:

- `G_L(X) > E_L(X)` at one specified height gives at least one witness.
- `limsup_{X→∞}(G_L(X)−E_L(X)) = ∞` gives infinitely many witnesses.
- A bound `G_L(X) ≥ c_L X/(log X)^A`, with fixed positive `c_L` and fixed
  `A`, along unbounded heights suffices for infinitely many witnesses.
- Positive upper density of the run endpoints also suffices.

The notation `G_L(X) ≫ E_L(X)` by itself is too weak if it means only an
unspecified positive multiplicative constant. That constant could be below
one. A ratio tending to infinity, or a verified numerical inequality in (1),
avoids that ambiguity. A lower bound of order `X^(1−θ_L)` is enough only if
its constant beats the upper-bound constant used for the exceptions.

The selected repository's exact density reduction is
[`reductions/Erdos396.erdos_396.R1.H2.R1.H3.R3.lean`](https://github.com/tharunekam/open-math-agents/blob/3b6b263ff8e2e361638a5e5ba920cb7989d174dc/reductions/Erdos396.erdos_396.R1.H2.R1.H3.R3.lean),
blob `b5c911821475845ece65dfd3fcde6a2c1133c112`. Its `H1` asks for positive
upper density of strings of length `k+2`, conditional on the preceding-width
witness. The first required new length is nineteen. Its `H2` already has a
complete proof on main; see `EXISTING_DENSITY_DEPENDENCIES.md`.
The weaker sufficient growth conditions above could prove the parent `H3`,
but do not themselves prove the stronger exact `R3.H1`.

## 2. What the checked literature actually supplies

**Ford–Konyagin.** [Author-hosted paper](https://ford126.web.illinois.edu/wwwpapers/binomial.pdf),
*Divisibility of the central binomial coefficient*, journal publication
Trans. AMS 374 (2021), 923–953; inspected author PDF dated January 24, 2025.
Theorem 1, p. 1, gives positive asymptotic density for `m^ell | C(m)` for every
fixed positive `ell`. Table 1, p. 2, lists the computed limiting value
`c_1 ≈ 0.11424`. Proposition 1, p. 5, bounds failure of the `X^δ`-smooth part
of `m` by `O(X exp(−1/(300δ)))` when `ell=1`. Proposition 3, pp. 9–11,
controls several large prime factors of one integer `m q_1…q_k`, under a
specified interval condition on each prime variable. It does not state a
consecutive-index correlation theorem.

**Pomerance.** [2015 paper](https://math.dartmouth.edu/~carlp/amm2015.pdf),
Theorem 3, pp. 640–642, gives infinitely many endpoints for each one-factor
backward condition, with a semiprime family of order `X/(log X)^2`.
Theorem 4, pp. 642–643, compares an individual shifted condition with a
shifted governor set up to a density-zero difference.
The newer [*Remarks on the middle binomial coefficient*](https://math.dartmouth.edu/~carlp/binomint.pdf),
Theorem 1, p. 1, gives density-one divisibility of the ascending product
`(m+1)…(m+k)` into `C(m)` for all `k≤η log m`, for fixed `η<1/log 4`.
Its p. 2 discussion acknowledges Ford–Konyagin. Thus the 2015 uncertainty
about positive density of individual governors is obsolete.

These results provide no lower bound for `G_L(X)` at `L≥19` that satisfies
(1). This is a conclusion about the precise theorems inspected, not a claim
that an exhaustive search of all mathematical literature was performed.

Positive density of one set cannot be multiplied across consecutive shifts.
For example, a set of positive density contained in the even integers has
no two consecutive members. Even knowing the same positive density for each
translate does not change that example. The known densities for higher
powers `m^ell` strengthen one index; they do not replace the missing joint
conditions at different indices. Finite CRT constraints similarly supply no
count of complete governor runs.

## 3. A precise useful reduction using the growing small-prime cutoff

This paragraph is our direct application of Ford–Konyagin Proposition 1.
For `0<δ≤1`, define

\[
H_{L,\delta}(X)=\#\{L\le n\le X:\
 \forall j<L\ \forall p>X^\delta,\quad
 v_p(n-j)\le V_p(n-j)\}.
\]

Only prime divisors of the window terms matter in this definition. For each
fixed `δ`, a term at most `X` has fewer than `1/δ` distinct prime factors
exceeding `X^δ`; there are therefore fewer than `L/δ` distinct factors to
check at a given endpoint, counted with repetitions across terms if needed.

Let `A_δ(m)` be the factor of `m` supported on primes `p≤X^δ`, including their
full exponents. Proposition 1 applied to each `m=n-j`, followed by a union
bound over `j`, gives an absolute constant `C` such that

\[
0\le H_{L,\delta}(X)-G_L(X)
\le C L X\exp(-1/(300\delta))
\tag{2}
\]

for sufficiently large `X` in the source's range. Every missed governor has
an unpaid prime at or below the cutoff, so it belongs to the counted union.
No independence of shifts is used in (2).

In particular,

\[
\limsup_{X\to\infty}\frac{G_L(X)}X
=\lim_{\delta\downarrow0}\limsup_{X\to\infty}
  \frac{H_{L,\delta}(X)}X.
\tag{3}
\]

To justify the limit, `G_L≤H_{L,δ}`, the right-hand limsup is monotone in
`δ`, and (2) bounds its difference from the left side by a quantity tending
to zero. This is a bounded-number-of-large-factors formulation of the missing
joint input, not a positive lower bound for it.

A concrete sufficient missing lemma would be: for one fixed `δ>0`, prove
`limsup H_{19,δ}(X)/X > 19 C exp(−1/(300δ))`. That would give positive upper
density of length-nineteen governor runs. More generally, any uniform positive
lower bound as `δ` tends to zero would suffice by (3). Neither statement is
proved here or stated by the inspected Ford–Konyagin theorem.

There is a specific obstacle to applying its single-integer prime-variable
estimate directly. Factorizations of several shifts have to satisfy

\[
m_j\prod_i q_{j,i}-m_0\prod_i q_{0,i}=-j.
\]

One cannot let these prime variables range independently. Alternatively,
encoding the other governor conditions as a restriction on one prime variable
does not establish the required bounded number of intervals for that variable.
An estimate for these restrictions would be additional mathematical work,
not an instance of the stated proposition.

## 4. A positive-density obstruction inside every fixed CRT progression

**Theorem.** Fix integers `L≥1`, `A≥1`, a residue `a`, and a finite set `S`
of primes. Let `P_S` be the set of endpoints `n≥L` for which every prime in
`S` pays its full valuation in `∏_{j<L}(n-j)`. Then

\[
\liminf_{X\to\infty}
\frac{\#\{L\le n\le X:\ n\equiv a\pmod A,\ n\in P_S,
\ \prod_{j<L}(n-j)\nmid C(n)\}}
 {\#\{L\le n\le X:\ n\equiv a\pmod A\}}
\ge\log2.
\tag{4}
\]

This allows `A=1`, `a=0`, `L=1`, and `S` empty. No coprimality assumption on
`a` and `A` is needed. The modulus, width, and selected prime set are fixed
before the height tends to infinity.

**Step 1: finite selected-prime payment has relative density one.**
For each fixed prime `p`, put `c_p=v_p((L−1)!)`. As proved in the transfer
note,

\[
v_p\!\left(\prod_{j<L}(n-j)\right)
\le\max_{j<L}v_p(n-j)+c_p.
\]

Thus failure at `p` is contained in the union of the events
`p^(t+1) | n−j` for some `j<L`, and `V_p(n)<t+c_p`.
The same finite carry moment and residue count, with
`B=max(2,max S)`, give `O_{L,S}(X^(1−σ))` exceptions for some `σ>0`.
For empty `S` there are no exceptions. Restricting to the progression cannot
increase their absolute number, whereas that progression has `X/A+O_L(1)`
members. The relative exceptional proportion therefore tends to zero.

**Step 2: a fresh large prime gives a disjoint failure family.**
For large `X`, every prime

\[
\sqrt{2X}<p\le X
\]

is outside `S` and coprime to `A`. If `p|n` and `n≤X`, then the units digit
of `n` in base `p` is zero and `2n<p²`, so doubling has no carries at all.
Hence `V_p(n)=0`, while the window includes `n` and costs at least one `p`.

For each such prime, CRT gives one residue class modulo `Ap` meeting
`n≡a mod A` and `n≡0 mod p`. The number of integers in `[L,X]` in that
class is

\[
\frac{X-L+1}{Ap}+O(1),
\]

with an absolute error below one. These families are disjoint: two different
primes above `sqrt(2X)` would have product exceeding `X`. Summing gives

\[
\#B_X=\frac{X-L+1}{A}
       \sum_{\sqrt{2X}<p\le X}\frac1p+O(\pi(X))
     =(\log2+o(1))\frac XA.
\tag{5}
\]

The last step uses the same reciprocal-prime estimate and `π(X)=o(X)` as
Pomerance's 2015 Theorem 3 proof, pp. 641–642. It requires no distribution
theorem for primes in arithmetic progressions; CRT is used only to count
integer multiples of each prime. Removing the `o(X)` selected-prime failures
from `B_X` preserves the asymptotic in (5), proving (4).

The finite-height lower bound before taking limits is also explicit:

\[
\#(B_X\cap P_S)\ge
\frac{X-L+1}{A}\sum_{\sqrt{2X}<p\le X}\frac1p
-\pi(X)-\#([L,X]\setminus P_S),
\]

once the primes in that interval avoid `A` and `S`.

This strengthens the prior arbitrary-threshold failure result to a positive
relative lower density. It does not exclude infinitely many successful
endpoints, an adaptive choice of moduli, or a successful subsequence of a
fixed progression. It is not uniform for arbitrarily growing moduli.

## 5. Why the density-one ascending theorem does not shift to this target

For `m≥0` and fixed `L≥1`, set

\[
A=\prod_{i=1}^L(m+i),\qquad
O=\prod_{i=1}^L(2m+2i-1).
\]

Iterating the elementary central-binomial recurrence gives the exact identity

\[
A\,C(m+L)=2^L O\,C(m).
\tag{6}
\]

Consequently

\[
A\mid C(m+L)\quad\Longleftrightarrow\quad
A^2\mid 2^L O\,C(m).
\tag{7}
\]

Let `p` be an odd prime with `p>2L−1`, dividing `A`. It divides exactly one
factor `m+i`. Modulo `p`, each factor of `O` is `2(s−i)−1`, a nonzero integer
of absolute value at most `2L−1`. Therefore `p∤2^L O`, and (6) gives

\[
V_p(m+L)=V_p(m)-v_p(A).
\]

At such a prime, the desired descending-window divisibility at `m+L`
therefore requires `V_p(m)≥2v_p(A)`. Ascending divisibility `A|C(m)` supplies
only one copy. This is the exact extra requirement lost by the proposed shift.
For a small illustration, `L=2,m=8` gives `A=90 | C(8)=12870`, but
`90 ∤ C(10)=184756`; at `p=5`, the valuation drops from one to zero.

## 6. Density equivalence, not a new existence theorem

The full-window and governor-run sets actually differ by a set of power-saving
size for fixed `L`. We already bounded `G_L\W_L` by (1). Conversely, if a full
window endpoint fails the governor condition at `m=n-j`, an offending prime
must satisfy `p≤2(L−1)`: for `p>2j`, the checked boundary identity gives
`V_p(n)=V_p(m)` whenever `p|m`, so the full-window payment would pay `m` too.
Each of these finitely many small-prime governor failures has power-saving
count by the same moment argument, now with window length one. Union over
the finitely many shifts yields

\[
\#((G_L\triangle W_L)\cap[L,X])=O_L(X^{1-\sigma_L})
\]

for some `σ_L>0`. For example, for `L≥2` one may use
`σ_L=log(6/5)/log(2 max(2,2L−2))`.
Thus their upper and lower densities agree. This concerns densities;
a density-zero difference can still contain infinitely many exceptional
witnesses, so it is not an equivalence of the bare existence assertions.

## Outcome and next mathematical input

The individual-governor density theorem is available and substantial, but
does not close the consecutive-index count in (1). Equations (2)–(3) isolate
a precise large-factor correlation input; (4) prevents treating finite CRT
payment as near-universal endpoint success; and (6)–(7) identify the missing
second valuation copy in an ascending-to-descending shortcut.

The already-present small-prime density proof must be reused, not claimed
again. The remaining exact parent target still requires an actual all-prime
endpoint or a proved joint count. No such endpoint or count is supplied here.
