# Two consecutive odd-width lifts cannot produce a late triangular difference

Start with any sufficiently large triangular input of odd decimal width. Apply the proposed variable-width lift twice, choosing either sign independently at each step. The decimal difference of the **second** lifted input is not triangular. In particular the operation cannot generate an unbounded orbit of simultaneous triangular inputs and outputs. This also excludes mixed choices of modular square roots and the singular branches at five, since the proof places the real square root strictly between consecutive integers. The original A087597 question concerns all triangular inputs and remains open.

## The high part on an exact decimal grid

Use the notation of the odd-width lift at the second step. Write \(w=2k+1,\ t=10^k,\ q=10t^2\) for the current input scale, \(x^2=8m+1\), and \(s=\pm1\) for its chosen sign. The successor input satisfies
\[
 m'=\frac{q^4}{18}+\frac{2q^3}{9}+
 \left(\frac29+\frac{s x}{6}\right)q^2+
 \frac{s xq}{3}+m.
\]
At the preceding step let \(u\) be the scale. The width relation gives \(t=10u^4\) for all sufficiently large original inputs. Setting \(h=u^2\) gives
\[
 x=\frac{20}{3}t+\frac{40}{3}h+O(u),\qquad h^2=t/10 .
\]
The preceding input root has magnitude \(O(u)\), uniformly over all original inputs of that width. Its adjacently differenced output need not be triangular. The two previously verified higher digit changes give
\[
 D(m')=q^3/5+q^2t+C_s q^2h+o(q^2h),\qquad
 C_+=18,\quad C_-=2 .
\]
The estimates are uniform in both choices of signs. [Original lift](../fresh-positive/variable-width-lift.md) · [Review of the high digit changes](../independent/variable-width-review.md)

Let \(V=q^2/100\), a decimal power, and decompose the **actual integer** \(D(m')\) as
\[
 L=D(m')\bmod V,\qquad
 A=\frac{D(m')-L-q^3/5}{q^2}.
\]
Since \(q^3/5\) is a multiple of \(V\), \(100A\) is an integer. The high estimate and \(0\le L<V\) give
\[
 A=t+C_s h+o(h).
\]
This identity retains all high decimal corrections inside the single, exactly quantized coefficient \(A\).

## The next transition below the cut

Separate the first three terms of \(m'\) as \(H\). Their fractional part at the \(q^2\) cut is determined by
\[
 \frac{H}{q^2}=\frac{(q+2)^2}{18}+\frac{s x}{6}.
\]
Here \(q+2\) is divisible by six, so the first summand is integral. Since \(x\) is odd, the fractional part of \(s x/6\) is \(1/6,\ 5/6\), or \(1/2\). Beyond the first fractional digit it has a repeated digit \(g\). For \(1/6\) it is six, and for \(5/6\) it is three. At \(1/2\), use the expansion approached by the remaining perturbation \(s xq/3+m\). Since \(m=O(q)\) and \(x\) tends to infinity, that perturbation is positive for \(s=+1\), yielding \(.5000\ldots\) and \(g=0\), and negative for \(s=-1\), yielding \(.4999\ldots\) and \(g=9\). Thus the only sets of possible digits are
\[
 s=+1:\ g\in\{0,3,6\},\qquad
 s=-1:\ g\in\{3,6,9\}.
\]
The transition between the exceptional first fractional digit and the repeating tail has its lower place at \(q^2/100=V\). Any such transition belongs to the high part. Every input digit below \(V\) in this representation of \(H\) is \(g\).

Put \(W=qt\). Then \(W/V=10/t\to0\), and
\[
 \frac{s xq}{3}+m=s\,\frac{20}{9}W+O(qh+q).
\]
At \(W\), the background has integer digits ending in repeated \(g\)'s and fractional part \(g/9\), using the consistent one-sided representation if \(g=0\) or \(9\). Adding the displayed leading perturbation gives
\[
 \frac{g}{9}+s\frac{20}{9}=2s+\frac{g+2s}{9}.
\]
In every permitted case \(g+2s\in\{1,2,4,5,7,8\}\). The integer change \(2s\) changes the digit *at* \(W\) from \(g\) to \(g+2s\) without carry into \(10W\). The subsequent fractional digits also equal \(g+2s\). Therefore the only new high difference below \(V\) is the digit two at weight \(W\).

For a precise remainder estimate choose the decimal power \(U=q\,10^{\lfloor3k/4\rfloor}\). Then \(qh+q=o(U)\) and \(U=o(W)\). The unperturbed fractional part at \(U\) after adding the \(W\) term is \((g+2s)/9\), bounded away from zero and one. Thus the remaining perturbation cannot change the input digits at and above \(U\) once \(k\) is large. The sum of all remaining difference digits at weights below \(U\) is less than \(U\). Consequently the exact low part satisfies
\[
 L=2qt+o(qt).
\]

## Comparing with a square

Let \(Y=\sqrt{8D(m')+1}>0\), as a real number. Substituting \(q=10t^2\) into the exact high/low decomposition gives
\[
 Y^2=1600t^6+800t^4A+160t^3+o(t^3).
\]
Taylor expansion of the square root through the cubic term is justified by \(A/t\to1\). The fourth-order remainder contributes \(O(t^{-1})\), and the error in the low part contributes \(o(1)\). Therefore
\[
 Y=40t^3+10tA-\frac54\,\frac{A^2}{t}
       +\frac5{16}\,\frac{A^3}{t^3}+2+o(1).
\]
Now \(A^3/t^3\to1\), and \((A-t)^2/t=C_s^2/10+o(1)\). Expanding \(A^2/t=2A-t+(A-t)^2/t\) yields
\[
 Y=40t^3+10tA-\frac52 A+\frac54 t
       +\frac{37}{16}-\frac{C_s^2}{8}+o(1).
\]
The first four terms belong to \(\tfrac1{40}\mathbb Z\) for \(10\mid t\) because \(100A\in\mathbb Z\). Multiplying the last two constant terms by 80 gives \(185-10C_s^2\), which is odd. Hence the displayed approximation places \(80Y\) at an odd integer plus \(o(1)\). If \(Y\) were an integer, \(80Y\) would be even and at least one unit from that odd integer. This is impossible for every sufficiently large preceding scale, independently of either modular branch or the previous output.

The obstruction is at a precision of one unit in the *new* square root. Selecting different signs at two and five changes none of its decimal terms. Any infinite construction using this form of lift would need to change the operation itself.

## Exact checks

The checker directly computes \(m',D(m')\) and \(100A\) with integers. If \(M\) is 80 times the proposed approximation without its error term, it tests the exact inequalities \((M-1)^2<6400(8D(m')+1)<(M+1)^2\). Twelve input orbits used initial triangular indices \(14,15,16\) and the four constant or alternating sign patterns, for six comparisons each. All 48 comparisons at current widths \(43,171,683,2731\) passed. All six allowed pairs \((s,g)\) occurred at each of those widths. At width 11 only one of twelve passed, and at width three none passed. These finite tests give no universal numerical cutoff for the asymptotic theorem. No Lean or official checker ran.

| Artifact | SHA-256 |
|---|---|
| [Exact integer check](check_lattice.py) | 9e88bd158b6549065fd1201377652c3dcc77aa084030866c81a2c11818b24547 |
| [All 72 comparisons](check-lattice-results.json) | 1a5cfc019db7e6e9601e16634aa6d9dc361699615477fe991ab13dfae298d88c |
