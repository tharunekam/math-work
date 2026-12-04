# Independent review of the Erdős 77 helper stack

Review date: 2026-12-04. Reviewer: fleet subagent `pr_audit`.

## Result

No mathematical defect was found in the four initially reviewed helper sources
or the subsequently completed CriticalCover checkpoint. Each
source hash matches its recorded successful checker receipt. The helpers prove
finite graph identities and inequalities with the hypotheses displayed in
their statements. They do not establish the existence or value of the full
diagonal Ramsey growth limit.

No additional Lean run was needed for this review. The current local dependency
commits were read directly from git and agree with the configured environment:
Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, with Lean 4.33.1.

| Reviewed source | SHA-256 |
| --- | --- |
| `ThresholdCloning.Checkpoint2.lean` | `6ef5d285fd3ea2500cf71b1fc22f1fd9ba38ba9a18e9aea6aa14e6e6c89764f5` |
| `CliqueDeletion.lean` | `1edb164b42d7136765d6a8f307e81c931cd388e6247b3fb059f4cc3ff2f84244` |
| `CommonNeighborhood.lean` | `04b78b479c8706154efefa729db34b635f240652e3c5cb85a13aea3bf976cf20` |
| `checkpoints/coupled_moments_m2/CoupledMoments.lean` | `12f0ed5d44d2bd04bbe15560242a612d8cc59e60f3a7ec66128353d3faf54118` |
| `CriticalCover.Checkpoint1.lean` | `ed00db805f69117cf2c2d425ec4a3443cf77912f125f152a3e5b8895324d96c1` |

The source scan found no `sorry`, `admit`, custom `axiom`, or `native_decide`
tokens. The logs report only `propext`, `Classical.choice`, and `Quot.sound`
for the audited endpoints. The Moments M2 command used profiling and saved a
header snapshot, without the warning-as-error flag used by the other three
receipts. Its complete log nevertheless contains no warnings or errors.
Its receipt records the Lean version and source hash, but not the dependency
commit fields; the final integrated receipt should include those fields.

## Mathematical scope and integration requirements

### Cloning

The pullback lemma correctly allows a noninjective vertex map: a clique itself
forces injectivity on its vertices, since a loop would otherwise be required.
The complementary-color clone identity is exact. The only pair collapsed by
the clone projection is the old vertex and its new copy; the added edge treats
that pair correctly.

The exact forbidden-clique count requires the original graph to be
`CliqueFree (n+1)`, as stated. Under this hypothesis every new forbidden clique
contains both copies and corresponds uniquely to an old `n`-clique through
the cloned vertex.

The critical coverage theorem requires the universal no-extension statement
over **every** graph on `Option V`. This is stronger than saying that one fixed
graph has no extension preserving its existing edges. The exact Ramsey
attainment theorem supplies the required universal statement when
`card V + 1 = diagonalRamsey (n+1)`. Positivity of the Ramsey number justifies
the predecessor cardinality at the critical order.

### Deletion

The forbidden-family lemma needs only nonempty forbidden sets. It does not
require each forbidden set to lie inside the initial vertex set; the proof
still works when the selected deletion vertex lies outside that set.

The clique specialization correctly requires a positive clique size. A
zero-clique cannot be removed by vertex deletion. For integration with Moments,
the filtered global clique family inside `commonTuple G t` must be identified
with `cliquesIn G (commonTuple G t) s`. This follows from the displayed
membership characterization and the fact that the initial global vertex set
is `Finset.univ`.

### Common neighborhoods

Complete cross adjacency implies disjointness of the two cliques, so the union
lemma has no missing disjointness hypothesis. The common-neighborhood exclusion
uses the exact sum `a+b`. For the intended application `a=s`, `b=k-s`, retain
`s ≤ k` so that the forbidden size is exactly `k`.

For an `s`-clique in a `(k,k)`-avoider, exact Ramsey attainment supplies the
bound `R(k-s,k)-1` on its same-color common neighborhood. The natural-number
predecessor is harmless: from `R-1 < card c` one obtains `R ≤ card c`, including
the degenerate `R=0` case. The proof must still use the exact attained Ramsey
property rather than assuming a numeric upper-bound witness is the minimum.

### Coupled moments

The moment identities count ordered `q`-tuples with repetition. Their sample
space has size `N^q`; it is not the family of unordered `q`-subsets. Symmetry of
graph adjacency justifies the transposition in the common-neighborhood double
count. Empty vertex types and `q=0` are handled consistently by the natural
power conventions.

The integer coupled inequality is valid even at `q=0`, but the usual real
normalization with the factor `2^(q-1)` requires `q ≥ 1`. For `q=0`, natural
subtraction truncates the exponent to zero, and the convexity inequality is
weaker by a factor of two. Division by `N^q` additionally needs `N>0` whenever
the normalized formula uses `1/N`.

The final finite hypotheses are exactly the per-tuple deletion estimate and
the per-clique common-neighborhood bound. Closing those hypotheses using the
reviewed deletion and Ramsey lemmas is legitimate. The separate census
`F.card + H.card ≤ choose N s` requires `s ≥ 2`: at `s=1`, every singleton is a
clique in both colors, so the sum is `2N`, not `N`. At `s=0`, the empty set is
also counted in both colors. With `s≥2`, a pair of distinct vertices prevents
a set from being a clique in both colors, giving disjointness and the stated
census bound.

### Actual critical-order coverage

The subsequently completed `CriticalCover.Checkpoint1.lean` correctly closes
the no-extension hypothesis using exact diagonal Ramsey attainment and proves
that critical avoiders exist. Its count follows from a finite union bound on
uniform families. Counting each color separately gives the stronger rounded
bound `2 ceil(N/(k-1)) ≤ M_(k-1)`. The division version explicitly requires
the denominator to be positive; the incidence version remains valid at zero.

The successful evidence is `CriticalCover.Checkpoint1.receipt.json`, recording
exit zero, no warnings, the standard three axioms, and hashes of the imported
cloning and Ramsey modules. The older `CriticalCover.check.json` records a
superseded failed development attempt and is not an acceptance receipt.

## Mixed-color pinning reaches a smaller diagonal Ramsey number

This gives a concrete additional finite interface, derived mathematically here
but not yet added to the Lean sources. Let `G` be a `(k,k)`-avoider. For a red
`s`-clique `S` and a blue `s`-clique `T`, define

`C(S,T) = (intersection of red neighborhoods of S)`
`         ∩ (intersection of blue neighborhoods of T)`.

For `s≤k`, every red `(k-s)`-clique in `C(S,T)` would extend `S` to a forbidden
red `k`-clique. Every blue `(k-s)`-clique would similarly extend `T`. Exact
Ramsey attainment therefore gives

`|C(S,T)| ≤ R(k-s,k-s)-1`.

Unlike same-color pinning alone, both target clique sizes decrease. If `S` and
`T` intersect, the mixed neighborhood is empty, so no extra disjointness
assumption is needed.

Write `c_red,s(N_red(v))` for the number of red `s`-cliques in the red
neighborhood of `v`, and similarly for blue. Interchanging the finite incidence
sum gives the exact identity

`sum_(S red s-clique, T blue s-clique) |C(S,T)|`
`  = sum_v c_red,s(N_red(v)) * c_blue,s(N_blue(v))`.

Now let `G` be critical, on `N=R(k)-1` vertices, with `k≥3`. The verified
critical coverage theorem puts each vertex in a `(k-1)`-clique of each color.
Deleting that vertex gives a `(k-2)`-clique in each corresponding neighborhood.
For `1≤s≤k-2`, each factor in the summand is consequently at least
`choose(k-2,s)`. If `M_red,s` and `M_blue,s` denote the two global clique counts,
the resulting actual cross-scale inequality is

`N * choose(k-2,s)^2`
`  ≤ M_red,s * M_blue,s * (R(k-s)-1)`.

The remaining gap is quantitative. The elementary upper bound on the pair
census is of order `choose(N,s)^2`; substituting it gives a negligible lower
bound for `R(k-s)` in the exponential Ramsey regime. A useful upper bound on
the relevant mixed pin-pair census or its weighted incidence is not supplied
by cloning, the separate-color moments, or this identity. Thus the relation
really reaches a smaller diagonal scale, but currently does not force cluster
uniqueness. It is a finite structural lead, not a claimed new solution.

## An actual cross-scale relation and its limitation

Let `R(k)=R(k,k)`. An elementary mixed-neighborhood argument gives, for `k≥2`,

`R(k+1) ≤ 2(k-1) R(k) + 2 ≤ 2k R(k)`.

Here is the finite argument. In a `(k+1,k+1)`-avoider, fix a vertex `v` and its
red neighborhood `S`. For each `w∈S`, the blue neighbors of `w` inside `S`
avoid a red `k`-clique (extend by `v`) and a blue `k`-clique (extend by `w`), so
there are at most `R(k)-1` of them. A maximal red clique in `S` has at most
`k-1` vertices; their closed blue neighborhoods cover `S`, giving
`|S|≤(k-1)R(k)`. Apply the same argument to the blue neighborhood and use a
critical avoider on `R(k+1)-1` vertices.

This is a specialized vertex-deletion estimate, consistent with the primary
literature: Yuval Wigderson, *Ramsey numbers upon vertex deletion*,
https://ywigderson.math.ethz.ch/math/static/VertexDeleted.pdf . It is not a
new theorem claim. The argument above has not yet been added to the checked
Lean sources.

It yields a real local regularity consequence: if `h(n)≥0` and
`h(n) log n / n → 0`, then

`log R(n+h(n))/(n+h(n)) - log R(n)/n → 0`.

Indeed, the increase in the numerator is between zero and
`h(n) log(2(n+h(n)))`, while changing the denominator costs at most
`(h(n)/(n+h(n))) log 4`. This controls short index windows, but does not compare
scales separated by a fixed multiplicative factor.

### Explicit obstruction to a local-ratio-only limit argument

The following integer sequence has strong adjacent regularity and two different
normalized-root limits. It is a countermodel to the one-dimensional numeric
conditions, not a proposed sequence of actual Ramsey numbers or graph witnesses.

For `j≥0`, put `m_j=4·3^j`. For the unique `j` with `m_j≤n<3m_j`, define

```text
h(n) = 2n - m_j/2       when m_j ≤ n ≤ 2m_j,
h(n) = n + 3m_j/2       when 2m_j ≤ n < 3m_j,
A(n) = 2^h(n).
```

The formulas agree at each junction. The values of `h` are integers, and each
increment is either 1 or 2. Therefore every adjacent ratio `A(n+1)/A(n)` is
exactly 2 or 4. Moreover,

`3n/2 ≤ h(n) ≤ 7n/4`,

so `n ≤ A(n) ≤ 4^n` for `n≥4`. In particular, the sequence satisfies the
consecutive upper bound displayed above, with room to spare.

At the two explicit subsequences,

`A(m_j)^(1/m_j) = 2^(3/2)` and
`A(2m_j)^(1/(2m_j)) = 2^(7/4)`.

Thus even a uniform upper bound on adjacent ratios, a uniform lower ratio
strictly above one, exponential upper and lower bounds, and local continuity
of normalized logarithms do not force a unique cluster point. A proof for the
actual Ramsey sequence still needs a genuinely macroscopic relation. The
countermodel does not assert that the off-diagonal Ramsey array or the full
finite-graph moment constraints permit these oscillations.
