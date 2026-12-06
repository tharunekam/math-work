# Transverse coefficient rectangles for remote factorial moments

A collision ray would yield an identity between the ordinary moment with factorial weights and the exceptional moment with rising factorial weights starting at 3. Each moving mark has a positive integer velocity and an integer offset. Its monomial is $2^e Z^v$. Mark offsets within a fixed velocity on one side are distinct. A common parameter translation lets us use positive physical exponents throughout. Zero-velocity marks are incorporated in the two fixed bases, each a set of distinct positive exponents. This is a necessary identity for a ray in the registered adjacent-support problem of @kamijyojapan.

## A forbidden local configuration

Let $a,b$ be positive integers, $g=\gcd(a,b)$, $A=a/g\ge2$ and $B=b/g\ge18$. Let $2\le k\le4$, $k<l\le4k$. Suppose the union of the positive velocity supports up to $17a+b$ consists of exactly
$$
a,\quad ka,\quad la,\quad b,\quad a+b.
$$
Then no collision ray has these velocities. Other velocities above this ceiling may occur in any number, with arbitrary offsets and multiplicities. For the 26 patterns other than $(k,l)=(4,16)$, cutoff $16a+b$ and $B\ge17$ suffice. The exceptional support need not contain an adjacent pair for this obstruction.

Introduce two formal variables of degrees $a,b$. For $0\le i\le N$ and $0\le j\le1$ take the coefficient with physical degree $ia+jb$, where $N<B$. Its only nonnegative atom coordinates are $(i,j)$. Every other pair is $(i+tB,j-tA)$, which has a negative coordinate if $t\ne0$. Larger velocities cannot enter these coefficients. The grades $(i,0)$ and $(i,1)$ therefore give separate polynomial coefficient equations. A speed with some other atom coordinates can also be omitted whenever no nonnegative subset containing it reaches the tested rectangle.

Write the visible axis positions as $(s,0)$ and transverse positions as $(s,1)$. Over both sides' actual marks set
$$
\alpha=\min_{(s,0),e} e/s,\qquad \beta=\min_{(s,1),e}(e-s\alpha).
$$
The second minimum can be negative. Subtracting the integral parts of both slopes from the offsets in these bidegrees multiplies each coefficient equation by a common nonzero power of two. We may use their fractional parts. If the fractional axial slope is $x/d$ in lowest terms, then $d$ divides a visible axis speed. The transverse fraction is $y/d$, where $y\equiv-xs\pmod d$ for some visible transverse position. At every grade divide the coefficient by $2^{F(i,j)}$, $F(i,j)=\lceil (xi+yj)/d\rceil$. All coefficients are integers. The carry when adding two grades is zero or one. At least one axis and one transverse class each has a mark at the attained, integral lower bound. The initial parity equations identify the ordinary and exceptional lowest bits at each class, since their singleton coefficients are odd and all terms with two or more marks have even coefficient. The fixed masks have zero low bit because their exponents are positive.

For a row of class masks, let $P_d(i)$ denote its normalized axis-only moment of order $d$ at grade $i$, including its own fixed base. If the transverse masks have integer values $m_s$, their grade-one row is
$$
d\sum_{s\le i} m_s P_{d+1}(i-s) 2^{F(s,1)+F(i-s,0)-F(i,1)}.
$$
Exactly one transverse mark occurs in each such subset. At bit depth $h$ the unknown extensions by $2^h z_s$ enter each coefficient linearly modulo $2^{2h}$. Two or more new marks contribute zero at that precision. The column for a new mark is $d$ times the normalized moment of order $d+1$ at the complementary grade, times the ceiling carry. Allowing all integral high words gives a necessary linear system. The solver checks inconsistent row combinations in the original matrix and projects every permitted next bit. A capped search is recorded as unresolved.

The 27 universal configurations use 513 independent slope phases and 7,167 modular systems. All close by precision eight bits. An independent literal subset evaluator checked 8,064 rectangular coefficients, including 32-bit evaluations, plus 4,032 high-word coefficient predictions.

## Primitive five-speed consequence

Earlier work in [FiveSpeedAtoms.md](FiveSpeedAtoms.md) reduced a primitive five-speed collision to minimum one or two coprime atom generators $a,b$ with $2\le a\le4$ and $b>a$. In the latter case $b\le16$. For the finite deduction, the source regenerates the 4,198 structurally possible two-atom spectra with the earlier exact verifier. For each, it retains precisely the velocities in the unaliased rectangle with $N=\min(17,b-1)$ and $j\le1$. In particular, a velocity outside the rectangle cannot contribute to one of its grades, by uniqueness of the atom representation there. Quotienting identical rectangular data produces 391 distinct systems of positions. Among them, 256 close, excluding 3,140 spectra. Only three with $b\ge17$ were unresolved by these rectangular tests. Their physical spectra $(2,8,17,19,32)$, $(3,12,17,20,48)$, $(4,16,17,21,64)$ are excluded by the previously checked univariate modular lift. These three use 246 phases, 32,419 systems and precision at most 16 bits. There remain 1,055 two-atom spectra after these tests. The separate primitive minimum-one case, finite collisions and other cardinality patterns also remain open.

Run `node verify-velocity-rectangles.cjs` in this directory. The adjacent manifest records complete counts. The coefficient computations and the two-atom enumeration use the earlier source files `verify-five-spectrum.cjs` and `verify-five-structure.cjs`. This is a mathematical supplement to the accepted two-child reduction under signed receipt 52181.
