# The least deletion-free affine slope for a finite Sidon prefix

Let \(F\subseteq[0,B]\) be a finite Sidon set of nonnegative integers, with an empty prefix allowed. Write

\[
\Delta^+ F=\{b-a:a,b\in F,\ a<b\}.
\]

**Theorem.** Fix integers \(q\ge1\) and \(c>2B\). The set
\[
F\ \cup\ \{qs+c:s\in S\}
\]
is Sidon for every Sidon set \(S\subseteq\mathbb N\) if and only if no member of \(\Delta^+ F\) is divisible by \(q\) and no member of \(F\) is congruent to \(c\) modulo \(q\). In every such union the points at most \(B\) are exactly \(F\).

Consequently, the least positive integer slope admitting some such offset is

\[
q_{\min}(F)=\min\{q\in\mathbb N:q>|F|,\quad q\nmid d\ \text{for every }d\in\Delta^+F\}.
\]

## Proof

An affine copy with positive slope is itself Sidon. Sums of two old marks are at most \(2B\), while every sum involving an image mark is at least \(c\). In a mixed sum \(f+qs+c\), reduction modulo \(q\) determines the residue of \(f\). Distinct old marks have distinct residues because \(q\) divides none of their positive differences. Thus equal mixed sums have equal old summands and equal image summands. Equality of a mixed sum and an image–image sum would force \(f\equiv c\bmod q\). These checks include doubles.

Both conditions have two-point certificates of failure.

* If \(a<b\) belong to \(F\) and \(b-a=qd\), take \(S=\{0,d\}\). Then \(a+(qd+c)=b+c\). The old summands are distinct, and \(c>B\) distinguishes old summands from new ones.
* If \(f\in F\) and \(c-f=qd\), take \(S=\{0,d\}\). Then \(f+(qd+c)=c+c\). Here \(d>0\) because \(c>2B\ge f\).

When no positive difference is divisible by \(q\), exactly \(|F|\) residues are occupied. A vacant residue exists precisely when \(q>|F|\). Choose an offset in any vacant residue class above \(2B\). Existence of the minimum also follows by taking \(q=B+2\), with \(c=2B+3\). The theorem applies equally to finite and infinite sources. A finite counterexample can be extended to an infinite Sidon source by repeatedly adjoining a new mark greater than twice the preceding maximum.

## Examples

| Prefix \(F\) | Positive differences | Least slope | Reason |
|---|---|---:|---|
| \(\varnothing\) | \(\varnothing\) | 1 | Every translation preserves Sidon sums. |
| \(\{0\}\) | \(\varnothing\) | 2 | One occupied residue and one vacant residue suffice. |
| \(\{0,6\}\) | \(6\) | 4 | The candidate \(3\) divides \(6\). |
| \(\{0,1,4\}\) | \(1,3,4\) | 5 | The candidate \(4\) divides an old gap. |

Even two old marks can force an arbitrarily large minimum. For \(M\ge2\), the prefix \(\{0,M!\}\) has a positive gap divisible by every integer \(1,\ldots,M\). Thus \(q_{\min}>M\). This explains why the allowed slope depends on the actual marks as well as their number.

The [independent finite replay](check_affine_slope.py) tested all 91 Sidon subsets of \(\{0,\ldots,7\}\), slopes 1 through 11, and one full period of offsets greater than \(2B\). It found two-mark counterexamples in every one of the 2,565 excluded cases. For the 3,441 admissible cases it checked 196,137 unions with finite Sidon sources. The universal quantifier is established by the proof above.

The [Lean source](W96AffineSlope.lean) states the fixed-offset equivalence, the admissible-slope equivalence, and the least-slope theorem. This elementary criterion optimizes integer affine copies that keep every source mark. The [digit-block construction](UNIFORM-PREFIX.md) allows finitely many deletions and has a different slope estimate.
