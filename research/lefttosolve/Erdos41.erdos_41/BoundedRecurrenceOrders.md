# Additive orders of unbounded integer sequences with bounded recurrence errors

Let \(p>q\ge 1\) be relatively prime integers and let \(a_n\) be an unbounded sequence of nonnegative integers. Suppose there are integers \(T,m_0\ge0\) with

\[
 |q a_{n+1}-p a_n|\le T\qquad(n\ge m_0).
\]

For every integer \(h\ge0\), there exists a \(B_h\) tail exactly when \(h<p+q\). Here \(B_h\) means uniqueness of unordered sums of exactly \(h\) terms, with repetitions allowed.

## Escaping the error bound

Choose \(N\ge m_0\) with \(a_N>T\), possible because unboundedness survives removing a finite prefix. Shift the origin to \(N\). From \(p\ge q+1\) one obtains \(q a_{i+1}\ge q a_i+(a_i-T)>q a_i\) whenever \(a_i>T\). Thus the shifted sequence is strictly increasing. The recurrence also gives two inequalities

\[
 p(a_i-T)\le q(a_{i+1}-T),\qquad
 q(a_{i+1}+T)\le p(a_i+T).
\]

For \(0\le i\le D\), iteration and multiplication by \(p^i\) show

\[
 |p^D a_i-a_D p^i q^{D-i}|\le T p^D,\qquad p^D\le a_D q^D.
\]

The second inequality uses \(a_0-T\ge1\). This permits a common rational approximation on each finite prefix using its last value. The approximation can vary with \(D\).

## The two sides of the order threshold

After equal exponent occurrences are cancelled, a nonempty pair of disjoint index multisets with equal exact sums of powers \((p/q)^i\) and equal length must have at least \(p+q\) terms on each side. The endpoint divisibility and mass comparison are certified by `RationalPowerRelations.budget`. Thus when \(h<p+q\), any remaining pair of disjoint, equal-length index lists containing at most \(h\) entries each has nonzero raw difference \(U\), computed with weights \(p^i q^{D-i}\).

If those lists have equal sums of the corresponding integers \(a_i\), the finite-prefix estimate gives \(a_D |U|\le 2hT p^D\le a_D(2hT q^D)\). The effective spacing lemma supplies the reverse inequality \(p^m q^{D-m}\le F |U|\) when every index is at least \(m\), with \(F=F(p,q,2h)\) independent of \(m,D\). Taking \(m=(2hTF+1)q\) suffices for \(p^m q^{D-m}>2hTFq^D\). The additive uniqueness follows. This is an explicit uniform cutoff after the first term above \(T\).

For \(h=p+q\), some exact integer defect repeats among disjoint adjacent pairs. If the repeated defect occurs at \(i\) and \(j>i+1\), the equality
\[
 q a_{i+1}+p a_j=p a_i+q a_{j+1}
\]
is a collision on the strictly increasing tail. Larger orders follow by appending equal terms. This applies arbitrarily far out.

## Real amplitudes and relation to the cubic problem

If \(C>0\), \(a_n\) is integer-valued and \(|a_n-C(p/q)^n|\le B\) eventually, the triangle inequality gives an integer bound \(T=\lceil(p+q)B\rceil\) for the adjacent defect. The sequence is unbounded. The integer theorem therefore classifies all positive real amplitudes, including irrational values. Its Lean statement uses the recurrence inequality and unboundedness directly. The separate `RationalPerturbationOrders.classification` accepts rational amplitude and a fixed two-sided approximation as formal hypotheses.

The escape branch grows at least geometrically, as \(p^D\le a_Dq^D\) shows. The result does not decide the cubic growth question.

## Pinned kernel records

* `power-kernel/UnboundedDefectOrders.lean`, `receipts/UnboundedDefectOrders-kernel.json` (unbounded eventual recurrence, exact equivalence).
* `power-kernel/RationalDefectPowers.lean`, `power-kernel/RationalDefectOrders.lean` (growth and exact inequalities for each endpoint).
* `power-kernel/UniformRationalSeparation.lean`, `power-kernel/RationalPerturbationTails.lean` (uniform separation and the raw-error criterion).
* `power-kernel/RationalPerturbationOrders.lean`, `power-kernel/RawRationalOrders.lean` (rational-amplitude form and finite unrounded powers).

The receipt for each module records Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, source SHA-256, command, exit status, theorem axiom output and nonempty compiled artifact size. The proofs use the standard axioms shown in the receipts.
