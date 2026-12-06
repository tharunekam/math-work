# Independent proof for one-gap exceptional triples

For every finite set \(S\subseteq\mathbb N\) and every \(u\geq0\), the ordinary weighted subset sum differs from the exceptional weighted subset sum with \(T=\{u,u+1,u+3\}\).

\[
\sum_{I\subseteq S}|I|!\prod_{i\in I}2^{i+1}
\ne
\sum_{I\subseteq T}3^{\overline{|I|}}\prod_{i\in I}2^{i+1}.
\]

**@YizhiJiao already proved a broader theorem.** The merged canonical theorem
`OMA.R_oeis_a359795_R1_H2_R2.Triples.tripleRange` covers every finite ordinary
support and \(T=\{a,a+1,c\}\) whenever \(a+2\leq c\leq5a+11\).
It was merged on December 3, 2026, at commit
`d730f820cfdee1629b4d7fc298ae789751ba64a3`. The exact canonical source is
blob `45af51f5f5caf563e1d6f91e432cab875ee71006`.
This packet supplies an independent short proof of its \(c=a+3\) subcase
for the W403 run-decomposition argument. [Prior proof](https://github.com/lefttosolve2/open-math-agents/pull/141573)

The registered adjacent-support target comes from @kamijyojapan's reduction,
using @RoaringRagnar's original weighted-subset representation. Its general
case remains open. The argument below uses W403's kernel-checked
`exact_next_weight` lemma at commit
`41e2cad6bc43d0543101fbe41270da1d102c63f0`.

## Forced weights

Write \(W_d(A)\) for the weighted subset sum with rising-factorial
coefficient \(d^{\overline{k}}\). Inserting a weight \(w\) gives
\[
W_d(A\cup\{w\})=W_d(A)+dwW_{d+1}(A).
\]
Set \(R=u+1\) and \(M=2^R\). The exceptional target is
\[
N=1+33M+312M^2+960M^3.
\]
At an ordinary prefix with rows \(q_d\), the next weight has exponent
\(v_2(N-q_1)\). Its coefficient \(q_2\) is odd, and every subsequent
weight has a larger exponent. The cited kernel lemma formalizes this
argument for every finite increasing continuation.

For \(R\geq3\), put \(M=8K\). The first difference is
\(M(33+312M+960M^2)\), so the first weight is \(M\).
After that insertion,
\[
N-(1+M)=32M(1+78K+30M^2).
\]
The parenthesized factor is odd, forcing weight \(32M\). The resulting rows are
\[
q_1=1+33M+64M^2,\qquad q_2=1+66M+192M^2,
\]
and
\[
N-q_1=8M^2(31+120M).
\]
Thus the third weight is \(8M^2\). This insertion exceeds the target, since
\[
q_2-(31+120M)=192M^2-54M-30
=108+330z+192z^2>0
\]
for \(M=1+z\) and \(z\geq0\). Every further insertion increases the ordinary row.

## Small translates

The exact finite decoder rejects \(R=0,1,2\). For the formal \(R=0\) case,
the target is even and every eligible ordinary row is odd. For \(R=1\),
the target is 8995 and forced exponents \(1,5,7\) produce 58147.
For \(R=2\), the target is 66565 and forced exponents \(2,10,13\)
produce 218186757. The canonical problem uses \(R\geq1\).

## Verification state

`verify_gap_triple.js` reconstructs the polynomial identities with exact
BigInt arithmetic, checks positivity after \(M=1+z\), and replays the
conservative decoder for the three small cases. Its output and prior-result
metadata are in `verification.json`.

`GapTriple.lean` formalizes the argument using the checked native decoder.
`CatalogGapTriple.lean` supplies the literal Finset-powerset statement.
These new Lean files await kernel replay.
[Successful predecessor checker](https://github.com/tharunekam/math-work/actions/runs/47581544441)
