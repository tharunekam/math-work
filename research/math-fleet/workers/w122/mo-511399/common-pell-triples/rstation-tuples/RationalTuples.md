# Published rational tuples and positive integral charts

## Source and arithmetic validation

The source is kiro_dioph7's version 2 of *What a null S-unit chain search says about rational Diophantine septuples*, dated 7 November 2026. Its supplement supplies the 4,340 sextuples in `m/sunit/regext/k4chain_P41s.csv` and the 60 almost-septuples in `m/relvar/types60.json`. The author credits the regular-extension construction to Dujella, Kazalicki and Petričević. [Primary publication](https://rstation.ai/problems/diophantine_septuple/papers/119)

The included compressed CSV expands to 353,290 bytes with SHA256
`9a504f9529051af716d06c4e970d2eb5f95a6c88118c8c33a7912991712e6ca7`.
Every tuple has six distinct nonzero rational entries. Independent integer numerator and denominator square roots verify all 65,100 pair products.

Choosing every coefficient triple gives 86,800 sources. Translate their monic cubic roots \(-ab,-ac,-bc\) so the least is zero, and divide the two root gaps by the largest. A source then has the model

\[
 Y^2=gZ(Z-p)(Z-1),\qquad 0<p<1,\quad g>0.
\]

Two records merge exactly when their \(p\)'s agree and their \(g\)-ratio is a rational square. This gives 86,373 oriented rational isomorphism classes. Comparison with the 381 coefficient triples in the archived source census gives exactly three matching sources and three matching classes. The exact source indices are in `source-audit-receipt.json`. The comparison universe is the included 381-triple snapshot. [Pinned earlier census](https://github.com/tharunekam/math-work/blob/2c6f6005d4465d78b93704a4120c18a6d1571bbe/research/math-fleet/workers/w122/mo-511399/two-saturation/two-orig-certificates.jsonl.gz)

The initial four points are the input zero and the three remaining tuple entries. Their named-origin tests give twelve primitive positive coefficient models, each carrying one positive input from that initial pool. All twelve coefficients, inputs and square roots appear in the source receipt. These computations used 168,920 named origins.

## Rational halves enlarge the available point pools

For a rational Diophantine coefficient triple use

\[
 E\colon Y^2=(X+ab)(X+ac)(X+bc).
\]

The point \(P_0=(0,abc)\) and the point \(P_d\) associated with another tuple member \(d\) have the same Kummer square classes \((ab,ac,bc)\). Consequently \(P_d+P_0\) has rational halves. In addition,

\[
 Q=(1,\sqrt{(1+ab)(1+ac)(1+bc)})
\]

has three square Kummer coordinates and has rational halves.

The implementation verifies every half by exact doubling. For a point \((X,Y)\) on a monic split cubic with roots \(e_i\), choose rational \(r_i\) satisfying

\[
 r_i^2=X-e_i,\qquad r_1r_2r_3=-Y.
\]

Writing \(s=r_1r_2+r_1r_3+r_2r_3\), the half is

\[
 \bigl(X+s,\,-Y-(r_1+r_2+r_3)s\bigr).
\]

The generator pool consists of \(P_0\), a chosen half for each further supplied point or its sum with \(P_0\), and the half of \(Q\). Thus the supplied points belong to the generated group after adjoining rational 2-power torsion. The enumeration permits dependencies among these generators. Representatives are reduced by sign and torsion before enumerating words.

## Every rational origin has an exact pairwise obstruction

Write the integral monic root gaps as \(0<p<q\), with \(\gcd(p,q)=1\). A positive integral coefficient chart has a rational origin \(O>q\) and slope \(t>0\), with

\[
 a=\frac tO,\qquad b=\frac t{O-p},\qquad c=\frac t{O-q}.
\]

If a destination \(Z\) represents a positive integer input \(x\), then

\[
 Z=O(1+ax),\qquad Z-p=(O-p)(1+bx).
\]

In particular \(Z>2q\). Two simultaneous destinations \(Z,W\) must satisfy

\[
 \gcd_{\mathbb Q}(Z,W)>q,\qquad
 \gcd_{\mathbb Q}(Z-p,W-p)>q-p.
\]

Here \(\gcd_{\mathbb Q}\) is obtained by using the least common denominator and then taking the integer numerator gcd. These conditions define the graph used in the certificate. Every set of simultaneous positive integral inputs is a clique.

A further exact filter uses \(Z=N/D\) in lowest terms. Put \(O=h/k\) in lowest terms. The primitive slope is \(L/k\), where
\(L=\operatorname{lcm}(h,h-pk,h-qk)\). Since
\(L\ge h(h-pk)/p>q(q-p)k^2/p\), cancellation in
\(Z=(h+Lx)/k\) gives

\[
 pN>q(q-p)D^2.
\]

Both filters use integer arithmetic.

When an origin is needed explicitly, any compatible pair determines
\(O=\gcd_{\mathbb Q}(Z,W)/j\), with a finite positive integer range for \(j\).
The engine also uses the analogous expression based at \(p\), chooses the smaller range, reconstructs the primitive coefficients, and verifies every original three-factor square.

## Complete radius-four result on the 60 almost-septuples

Independent checks verify exactly twenty square pair products in each seven-element source. The unique failing pair leaves five entries available as coefficients. Their ten triples give 600 curves. Each curve has four further rational marked inputs, input zero and the canonical point \(Q\).

For each of these 600 records the computation enumerates every signed word of \(\ell^1\)-norm at most four in the displayed half-generated pool, modulo simultaneous negation, and every rational 2-power torsion translate. The original supplied points are included explicitly.

| Exact quantity | Count |
|---|---:|
| Curves | 600 |
| Verified source pair products | 1,260 |
| Successful half choices | 3,000 |
| Signed words modulo negation | 346,128 |
| Finite torsion-translated visits | 1,383,142 |
| Distinct eligible coordinates, summed over curves | 18,665 |
| Necessary pair edges, summed over curves | 122 |
| Maximum clique number on any curve | 2 |
| Omitted origin pairs | 0 |

Therefore every positive primitive integral coefficient chart contains at most two inputs from any one of these 600 finite point pools, across all rational origins. This statement covers the stated word pools. Higher group words provide a further search universe.

The per-curve table `almost-radius4-expected.tsv` records the generator count, torsion count, word count, visits, eligible coordinates, edges, clique number and origin statistics. Its 600 rows were produced by the native GMP computation and summed independently.

## Five-input positive control

On the published model \((1,2,53)\), the five supplied inputs are

\[
 1,\ 8,\ 12,\ 25,\ 840.
\]

The same root-coordinate and origin routines recover all five exactly. The control has five eligible coordinates, ten pair edges, clique number five and eleven origin-ratio tests. All original square roots are checked. The control uses only the supplied points and their torsion translates.

## Reproduction

Run `python3 replay.py` in this directory. It expands the pinned CSV, repeats the complete source audit, compiles the GMP group engine, repeats all 600 radius-four records, compares their bytes with the archived table, and verifies the five-input control.

The separate scripts `rstation-extra-point.py` and `rstation-group-prepare.py` prepare the complete 86,373-curve sextuple pool for a larger positive search. The native group engine accepts the input filename, output prefix and radius as its three arguments. Each curve is processed independently to bound memory consumption.
