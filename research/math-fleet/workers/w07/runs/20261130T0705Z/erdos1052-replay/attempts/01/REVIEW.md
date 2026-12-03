# Independent review of the Erdős 1052 R47 replay proof

**Result: source, mathematics and scope pass; actual Lean compilation remains pending.**

The reviewed file proves the exact registered target
`Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1`.
This review covers the actual 8,128-byte source, not merely the author's outline.
Its SHA256 is
`c9ce81b881fcdf93bc31b14c0e5eb9eef86ae6d61d00e907ac3f9e34c061718d`
and its Git blob is `c167ebeab306d12d3fe88a58c8671a7fe8a79e9a`.
The companion `REVIEW.json` records 28 passing checks and no outstanding source
or mathematical issue. This review did not execute Lean and does not assert an
actual axiom report, official acceptance, normal PR acceptance or merge.

## Exact statement and source

The registered reduction is
[`Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.lean`](https://github.com/tharunekam/open-math-agents/blob/e191f84ed55c2358d609a1160837cbc1397e06bd/reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.lean),
Git blob `39c3b79102e2499a996e5e54c6b69e6782e95088`, SHA256
`33ce53c3de1c434b848edb8def0213e5f8ece9f97e6b0a810a2171c0adee0ceb`.
Its exact bytes were independently fetched at the frozen checker commit.
Complete main-branch deltas establish the same source at the latest admission
snapshot, `9bd5362d2209b85a33059824a7fcdfd1e1b5a178`.

For arbitrary natural numbers D, x and L and a finite set S, H1 assumes x > 0,
every p in S is prime with p > 2, p does not divide D and p < L, and

\[
x\prod_{p\in S}(p+1)=D\prod_{p\in S}p.
\]

The pivot is the maximum, expressed as a finite supremum, of the prime factors
of the current numerator that do not divide D. The state advances from (x,L)
to (x+x/p,p) when its pivot p satisfies 2 < p < L, and otherwise stays fixed.
The conclusion says its first coordinate equals D at every iteration
k ≥ |S| and is strictly below D at every iteration j < |S|.

The file's `pivot` and `advance` definitions reproduce these definitions
exactly. Its `Replay` predicate keeps the numerator and threshold universally
quantified inside the support-induction predicate. The final `OMA.solution`
has the registered H1 type itself. Its explicit `change` repeats all the
original premises and conclusions using the definitionally identical helper
function; it adds no assumptions.

## Largest-pivot argument

The first helper shows that a prime r dividing a product of prime members of
S belongs to S. Assuming r is absent, primality makes r coprime to each member
of S: divisibility by one of those primes would force equality. Coprimality
with the product then contradicts the given divisibility.

For nonempty S, let q be its maximum. Each p in S is an odd prime, so 2 divides
p+1. If q also divided p+1, distinctness of the primes 2 and q would imply
2q divides p+1. Since p+1 is positive, this yields

\[
2q\le p+1\le q+1,
\]

which contradicts q > 2. Thus q is coprime to every successor factor and to
their product. The balance identity and primality then force q to divide x.
Because q does not divide D and x is nonzero, q belongs to the filtered prime
factor set used by the pivot.

Conversely, every prime r in that filtered set divides x but does not divide
D. Balance forces r to divide the support product, and the first helper puts
r in S. Consequently every filtered prime is at most q. This upper bound and
membership of q identify the supremum exactly.

The proof uses only this subset inclusion plus membership of the maximum.
It never assumes the entire filtered prime-factor set equals S. That stronger
assertion would be false: D=8, x=5 and S={3,5} satisfy the balance identity,
but the filtered prime-factor set of x contains only 5.

## Exact division and preserved balance

The update uses natural-number division only after proving q divides x.
The source records the exact identity q·(x/q)=x. Let U=S.erase q and
y=x+x/q. Splitting the two finite products at q gives a calculation proving

\[
q\left(y\prod_{p\in U}(p+1)\right)
=q\left(D\prod_{p\in U}p\right).
\]

Since q > 2, cancellation of the nonzero factor q is valid in the naturals.
This proves the exact balance for the erased support. The proof does not
replace floor division by an approximation or omit a factor during
cancellation.

Every member of U retains primality, the lower bound p > 2 and nondivisibility
by D. Removing the actual maximum gives the strict upper bound p < q, which
is the threshold required for the next state. If x/q were zero, the exact
quotient identity would force x=0, contradicting the original premise.
Therefore y>x>0.

## Induction and all iteration endpoints

The induction is `Finset.eraseInduction` with property `Replay D`. The
numerator x and threshold L occur inside that property, so the induction
hypothesis genuinely applies to the changed state (y,q).

For empty support, balance gives x=D. Every prime factor of D divides D, so
the filtered set is empty and the pivot is zero. The guard fails and the
state (D,L) is fixed for every L. `Function.iterate_fixed` supplies equality
for every iteration. There is no natural j < 0.

For nonempty support, the source invokes the erased-support induction
hypothesis at (y,q). Its iteration-zero conclusion gives y≤D: equality when
U has cardinality zero, and strict inequality when U has positive cardinality.
Combining x<y with y≤D proves the original initial deficit x<D. This avoids
requiring a separate strict comparison of the two support products.

The cardinal identity is |U|+1=|S|. The proof uses the input-oriented identity

\[
f^{[n+1]}(a)=f^{[n]}(f(a)),
\]

which is the unprimed `Function.iterate_succ_apply` in the pinned Mathlib.
For every k≥|S|, k is positive in the nonempty case, so the successor rewrite
reduces the conclusion to the erased terminal clause at k−1≥|U|. For j<|S|,
j=0 uses x<D; otherwise the same rewrite applies the erased strict clause
at j−1<|U|. The equality endpoint k=|S| and the last strict endpoint
j=|S|−1 are both included.

No separate positivity assumption on D is added. D=0 cannot provide a
counterexample under the original positive-numerator balance premises, and
the formal argument retains it within the original quantification. No
squarefreeness or prime-factor multiplicity assumption on x is introduced.

## API and elaboration review

The critical APIs were checked against the source-bound map for Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, including finite-product
coprimality, maximum membership and erasure bounds, the exact product split,
zero-aware cancellation, erase induction and the iteration identities.
The odd-prime successor and distinct-prime divisibility signatures were
also independently read at that pin. A supplemental direct fetch of
`Mathlib/Algebra/Ring/Parity.lean` has Git blob
`8672c229f5f79c68409a19d56dec0553366582b3` and SHA256
`c710e4b51d5ffc9df4e2cc16bad357ab152b1ae5ff05e8fb68a1e3812e6a3b68`.

`Nat.mul_div_cancel'` and `Nat.le_of_dvd` were checked through preserved typed
usage in the selected repository, rather than a direct read of their
defining Lean-core file. The empty-or-nonempty split likewise has pinned
Mathlib typed usage. Final type inference and tactic elaboration still need
the actual compiler.

The initial 7,799-byte draft was changed before compilation only to insert
the explicit final quantified goal. This safeguards the final introductions
against the two leading local `let` bindings in the registered H1. The
mathematical body, helper definitions, hypotheses and conclusion were
unchanged; the complete source delta is recorded in `ENTRANCE.diff`.

## Dependency and scope boundaries

There is one import, the exact registered reduction. Every new helper claim
is proved in the file. The executable source contains no new axiom,
`sorry`, `admit`, unsafe implementation, native decision primitive,
evaluator, option change, attribute change, macro or elaborator extension.
It invokes no parent `main` theorem, original conjecture or sibling H2/H3
proof. Ordinary classical reasoning and standard tactics remain subject
to the actual kernel axiom report.

This result is the unbounded conditional replay H1. The existing H2 proof
is separate, H3 remains open, and neither an ancestor closure nor the full
Erdős 1052 conjecture is claimed. Actual acceptance requires the hosted
official checker, exact rooted statement guard, successful exit codes and
acceptable transitive axiom report for these exact proof bytes.
