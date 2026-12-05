# Exceptional APN rational exponents and binary cyclic codes with two fixed power checks

Fix a nonzero rational number $e$. In a binary field $\mathbf F_Q$ use the power
$x^e$ on nonzero elements when the denominator of the reduced fraction is
invertible modulo $Q-1$, and set its value at zero to zero. Call $e$
exceptional if this function is almost perfect nonlinear in infinitely many
eligible extension degrees $m$, where $Q=2^m$.

**Classification.** Up to multiplication by $2^k$, $k\in\mathbf Z$, the
complete list is
\[
 -1,\qquad 2^j+1,\qquad (2^j+1)^{-1},\qquad
 2^{2j}-2^j+1,\qquad (2^{2j}-2^j+1)^{-1}\qquad (j\ge1).
\]
Here reciprocals are rational numbers. No primality or permutation condition
is imposed on the numerator of a reduced exponent.

There is a corresponding classification with *neither* coordinate assumed
to be a permutation. Take any fixed nonzero signed integers $A,B$ and impose
the two binary cyclic-code checks $\sum c_x x^A=\sum c_x x^B=0$ at the
nonzero positions $x\in\mathbf F_Q^\times$. Equivalently, for a primitive
element $\alpha$, the zeros are $\alpha^A,\alpha^B$ at code length $Q-1$.
Remove powers of two from each check separately, divide by their common
positive gcd, and identify pairs up to swapping and simultaneous sign change.
The code has minimum distance at least five for infinitely many extension
degrees precisely for normalized pairs
\[
 \{1,-1\},\qquad \{1,2^j+1\},\qquad \{1,2^{2j}-2^j+1\}\quad(j\ge1).
\]
On every sufficiently large field all other fixed check pairs have a
nonzero word of weight at most four. For two coprime odd absolute exponents
both greater than one, [the quantitative count](TWO-ZERO-WEIGHT-FOUR.md)
gives quadratically many words of weight precisely four.

## The power-exponent classification

A rational power of two on the output is a field automorphism. It preserves
all differential multiplicities. Normalize the rational exponent to
$\pm a/b$ for coprime positive odd $a,b$. For both indices greater than one,
the [positive](../POSITIVE-RATIONAL-ALL-DEGREES.md) and
[negative](../ALL-NEGATIVE-RATIONAL-MAXIMA.md) geometric results give at
least six inputs at one regular derivative output for all large eligible fields.

For clarity the positive result applies to either order of $a,b$, requiring
only the invertibility of the chosen denominator. At a physical ratio $w$,
the invariant is
\[
 R_{a,b}(w)=\frac{(1+w^a)^b}{(1+w^b)^a}.
\]
Swapping the indices sends the target to its reciprocal. Thus the same
good physical tuples exist in either orientation, before applying any
eligibility condition. To obtain the original inputs choose
$x=(1+w^b)^{-1}$. For eligible $b$, if $t^b=x$ then $(tw)^b=x+1$.
The actual derivative therefore has $b$-th power $R_{a,b}(w)$.
Recovering its value and distinguishing inputs only uses invertibility of
$b$. This argument also transfers the exact positive maxima and the
orientation-independent physical upper bound, since target reciprocal
preserves all local fibre sizes and fixes the endpoint output one.

For negative integers $-a$, $a>1$, the
[negative-power maxima](../ALL-NEGATIVE-POWERS-EXACT.md) and the negative
Mersenne case give at least six in every sufficiently large degree.
The case $a=3$ has eventual maximum six or eight. For $-1/b$, $b>1$, the
map is the inverse permutation of $x^{-b}$ on each eligible field;
inverse permutations have equal differential uniformity by swapping the
input and output increments. For $-1$, away from the endpoints the
derivative at one is $1/(x^2+x)$. The output one has the two endpoints
in every field, and the two additional roots of $x^2+x+1$ precisely when
$m$ is even. Every other output has at most two inputs. This gives APN
in every odd degree and uniformity four in every positive even degree.

Positive index one is linear and its derivative is constant. For the
positive integers $a\ge3$, the remaining necessity is exactly the
Hernando–McGuire theorem. Gold and Kasami–Welch powers are APN, in
particular for odd extension degrees $m$ prime to $j$. Infinitely many
such $m$ also make the exponent invertible modulo $2^m-1$: take odd
prime $m$ exceeding $j$ and every multiplicative order of two modulo a
prime divisor of the fixed exponent. No such order is one. Thus the
reciprocal permutations are APN infinitely often as well. Necessity for
the reciprocal follows because every eligible reciprocal is the inverse
of the integer power on that field. For the fixed-integer theorem and its
coding formulation see F. Hernando and G. McGuire, *Journal of Algebra*
(2011), [DOI](https://doi.org/10.1016/j.jalgebra.2011.06.019). For
the Gold and Kasami families and APN parameters see C. Carlet,
*Boolean Functions for Cryptography and Coding Theory*, Section 11.5,
[author's text](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf).

## Cyclic-code normalization and the nonunit case

Binary checks are invariant under squaring. Reversing the positions interchanges
the signs of both exponents at once. If their odd common factor $c$ is a
unit modulo $Q-1$, $x\mapsto x^c$ permutes positions. If $c$ is a nonunit,
two different positions have identical columns in the two checks and give
a weight-two word. The infinitely many large odd prime degrees used above
can simultaneously be chosen to make $c$ a unit. It suffices to consider
coprime odd signed checks.

When one coordinate is a unit, we can use it to relabel the columns as
the graph of a single power, together with the origin. The graph of a
function sending zero to zero has no two distinct unordered pairs of
distinct points with the same coordinatewise sum exactly when it is APN.
A collision with the origin gives a weight-three codeword; one involving
only nonzero positions gives weight four. No nonzero column vanishes,
and the unit coordinate ensures no repeated columns. Thus the code has
distance at least five exactly when the power is APN. For the normalized
positive singleton pair $\{1,1\}$ every three distinct $x,y,x+y$ with
nonzero entries give a word of weight three, once $Q\ge4$.

There is an elementary independent check when both coordinates are
nonunits: choose $s\ne1$ with $s^A=1$ and $t\ne1$ with $t^B=1$. Their
orders are coprime, so $1,s,t,st$ are distinct. The two coordinate sums
over this four-element rectangle vanish. This proves that nonunit degrees do
not create additional exceptional check pairs. The companion weight
calculation treats those degrees quantitatively.

These statements concern fixed integer checks and fixed *rational
exponents* as the binary extension varies. The integer classification
is due to Hernando and McGuire. For background on binary two-zero codes
and the Melas family see P. Charpin, *Open problems on cyclic codes*,
Section 3.4.2, [author's chapter](https://www.rocq.inria.fr/secret/Pascale.Charpin/HB-coding.pdf).
