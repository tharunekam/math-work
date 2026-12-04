# Generating all candidates for the offset relation \(D(T_{5n})=T_n\)

The centered roots for this equation are \(10n+1\) and \(2n+1\). Their ratio varies with \(n\); they differ from exact proportionality by \((10n+1)-5(2n+1)=-4\). There is an actual positive example at \(n=6\), with \(T_{30}=465\) and \(D(465)=21=T_6\). The following generator covers **every** possible index separately at each decimal length. At most 780 indices need evaluation at any length of at least four digits. All sufficiently large candidates are within fixed additive distances of scaled powers of ten times one of six explicit quadratic irrationals. It remains open here whether the equation has infinitely many successes.

## Upper digits with a variable low carry

Write \(m=T_{5n}\), suppose first that \(n>0\) solves the equation, and let \(l\) be the decimal length of \(m\). The identity \(T_{5n}=25T_n-10n\) gives the exact positive-input condition
\[
                       m=25D(m)-10n.
\]
The carry recurrence of the [fixed-ratio argument](square-ratio-determinism.md) applies with variable initial carry \(c_0=-10n\). From current digit \(d\) to next digit \(e\) it reads \(10c'=c+25|d-e|-d\). It terminates at \(c=d>0\). At every productive state \(c\equiv d\pmod5\), including the terminal one, and any valid successor is uniquely determined by
\[
                       e\equiv c\pmod2,\qquad
                       2e\equiv (c-d)/5\pmod5.
\]
We need this deterministic rule only after a cut placed high enough to absorb the unknown initial carry.

Set \(k=\lceil l/2\rceil+1\). Since \(m\ge25n^2/2\) and \(m<10^l\), we have \(10n<3\cdot10^{l/2}<10^k\). For \(k<l\), let \(m_{\rm low},D_{\rm low}\) be the least nonnegative residues of \(m,D(m)\) modulo \(10^k\). The latter includes the difference crossing into the first high input digit. The exact carry at that high digit is
\[
            c_k=\frac{-10n+25D_{\rm low}-m_{\rm low}}{10^k}.
\]
It is integral and lies strictly between \(-2\) and 25. Thus regardless of \(n\) there are only 52 possible starting states at the cut: \(-1\le c_k\le24\) and either of the two digits \(d\equiv c_k\bmod5\). From each, generate \(h=l-k\) digits counting the initial high digit. Keep the word only if its last state satisfies \(c=d>0\). Read the generated digits in reverse to get the high integer \(V\).

Each retained word determines the interval \(V10^k\le m<(V+1)10^k\). The greatest \(n\ge0\) with \(T_{5n}\le u\) for an integer \(u\ge0\) is exactly \(\lfloor(\lfloor\sqrt{8u+1}\rfloor-1)/10\rfloor\). Therefore one can list all candidate indices in the interval with two integer square roots. Consecutive values of \(T_{5n}\) there are separated by \(25n+15\ge5\sqrt{2m}\ge5\sqrt2\,10^{(l-1)/2}\). The interval width divided by this spacing is at most \(100/(5\sqrt2)<15\), so there are at most 15 indices per starting state. Testing the original decimal equation on the union of these intervals is exhaustive. For lengths one through three use the integer-square-root bounds on the entire length interval directly. The index zero gives a separate trivial solution.

## The six possible irrational leading coefficients

The transition from a compatible state remains compatible: the parity rule makes the carry integral and the congruence modulo five makes it equal to the next digit modulo five. The stationary bound \(-1\le c\le25\) follows from the recurrence and the digit range. Thus following each of the 52 starts to its first repeated state is a finite exact calculation. It takes at most 13 digits before a cycle starts. The four cycles, including two without an accepting state, are

| Cycle in units-first order | Periodic most-significant mantissas at accepting positions |
|---|---|
| \((2,7),(3,3),(5,5),(5,0)\) | \(0.\overline{3255},\ 0.\overline{5325}\) |
| \((0,15),(9,24),(4,14),(6,6)\) | \(0.\overline{6490}\) |
| \((0,0)\) and \((9,-1)\), each a fixed state | None |

For sufficiently large \(h\), a retained path ends at a cycle acceptance and at most 13 of its digits come from before the cycle. Consequently \(m/10^l\) shares at least \(h-13\) significant digits with one of
\[
                \rho\in\{1085/3333,\ 1775/3333,\ 590/909\}.
\]
Here mantissas are measured as numbers between zero and one. The error is at most \(10^{13-h}\), uniformly over the starting state and over all low digits of \(m\).

Set \(l=2j+s\), \(s\in\{0,1\}\). The identity \(n=(\sqrt{8m+1}-1)/10\) implies
\[
         n=\frac{\sqrt{2\rho\,10^s}}5\,10^j + O(1).
\]
Indeed the error in the scaled square root is \(O(10^{l/2+13-h})\), and \(l/2-h=k-l/2\le3/2\). All implicit constants are absolute in this single equation. Each of the six leading numbers is irrational, since the prime 101 occurs to odd valuation in its squared value. Thus the remaining candidates come from decimal truncations of specified square roots with bounded integer adjustments. The exact interval generator above avoids estimating the implicit constant and still makes at most 780 direct tests at any given large length.

The self-contained program verifies the cycle and mantissa tables and compares the generated successes through seven decimal digits against a direct full index loop. That range gives the one positive match \(n=6\). It also evaluates all candidates for lengths 32 through 39, covering four successive cycle phases for each parity beyond the longest initial transient; these lengths give no match. The proof of all-length coverage is the upper-carry argument. The tests do not establish finiteness or infinitude of the remaining square-root-truncation problem. [Generator](affine_offset.py) · [Exact receipt](affine-offset-results.json)
