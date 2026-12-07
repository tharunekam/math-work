# Eighteen independent translates in every viable first row

Write the normalized first sign row as $F_1(x)=A(x^2)+xB(x^2)$, where $A(t)=\sum a_{2j}t^j$, $B(t)=\sum a_{2j+1}t^j$ and $a_0=1$. If the nine-row signed partition product is integer-ternary through degree **59**, the following 18 vectors in $\mathbb Q^{30}$ are linearly independent:
$$A,tA,\ldots,t^8A,\qquad B,tB,\ldots,t^8B
\quad\pmod {t^{30}}.$$
The entries are just the indicated first-row signs and zeros from shifting. In particular some $18\times18$ minor has absolute value at least $2^9$: subtract its $A$-column from its $B$-column at each shift, leaving nine even columns. The other eight raw rows are unrestricted.

More precisely, a rational quotient $P/Q$ with $Q(0)\ne0$ and degree bounds $(d,d)$ cannot agree with $B/A$ through order $(H-1)/2$ at the following horizons.

| Degree bound $d$ | Integer flatness horizon $H$ |
|---:|---:|
| 4 | 43 |
| 7 | 47 |
| 8 | 59 |

This rules out infinite first rows with those rational parity quotients, even when both $A$ and $B$ have an arbitrary nonrational common factor. The finite theorem makes no assumption that either even or odd subsequence is rational.

## From flatness to a finite calculation

For $U(F)=xF'/F$, the first row and the putative target $C$ must have equal ghosts at indices coprime to 210: the eight other logarithmic derivatives are supported on multiples of their weights. The target is zero at even partition parity and one of the signs at odd parity. Replacing $x$ by $-x$ allows $a_1=1$. This negates $B$ and leaves all rank and rational approximation assertions invariant.

An even unit makes no contribution to any odd ghost. If $B/A$ agrees through order $(H-1)/2$ with $P/Q$, the odd ghosts of $F_1$ through $H$ therefore agree with those of the small polynomial $Q(x^2)+xP(x^2)$, normalized by $Q(0)=1$. Indeed dividing $F_1$ by the even unit $A(x^2)$ gives $1+x(B/A)(x^2)$, and clearing the even unit $Q(x^2)$ gives the polynomial. The same argument is valid over both finite fields in the computation.

A rational approximation between two *finite* sign words can have denominators. To justify reduction to finite fields, view $QB-PA=0$ through the required order as a matrix relation on the indicated shifted $\{-1,0,1\}$ columns. Normalize the coefficient of the unshifted column $B$ to 1. Express $B$ using a basis of at most $r\le2d+1$ of the other columns. Choose $r$ rows on which that basis is nonsingular. Cramer's rule gives an integer relation with $0<|Q(0)|\le r^{r/2}$ by Hadamard's inequality (the rank-zero case is impossible, since $B(0)\ne0$). For $d\le8$ one has $17^{17}<(65521\cdot1000003)^2$. At least one of the two primes does not divide $Q(0)$. An approximation over $\mathbb Q$ would consequently be visible in that field.

## Exhausting all normalized type-$(d,d)$ models

The computer checks work in characteristics 65521 and 1000003. Enumerate the initial $4d+1$ first-row signs with $a_1=1$ and form the first $2d+1$ coefficients of $L=B/A$. Intermediate gates discard a raw prefix only if no legal target has the same hashed ghost prefix. A true equality necessarily passes; hash collisions can only admit extra candidates. Final candidates have all rough congruences rechecked against their actual target coefficients.

If a normalized $P/Q$ of type $(d,d)$ matches these initial coefficients, its rational function is unique: two choices would have a cross-product difference of degree at most $2d$, divisible by $t^{2d+1}$. The first implementation uses Berlekamp–Massey on $L_1,\ldots,L_{2d}$. For a true model, $(L-L_0)/t$ has a recurrence of length at most $d$ since its numerator has degree at most $d-1$. When the minimal finite recurrence has rank at most $d$, multiply by the resulting denominator to recover the numerator.

The other implementation solves directly for $Q_1,\ldots,Q_d$ by row reduction, imposing $Q_0=1$ and $(QL)_n=0$ for $d<n\le2d$. A consistent system yields $P$ from the coefficients of $QL$ through $d$. Any free coefficients can be set to zero by uniqueness of the rational function just proved.

For each normalized polynomial the programs compare its rough ghosts with targets through 43 and then enumerate the remaining ternary target signs to the stated test horizon. The stored transcripts print zero passes through 43 for $d=4$ and latest surviving degrees 46 and 58 for $d=7,8$. The search does not need to impose any physical raw-sign constraints beyond the first $4d+1$ signs. Completeness uses emptiness of this larger family. Exact finite witnesses in **examples.json** demonstrate that the necessary ghost tests, together with the raw sign and rational-approximation conditions, do admit examples through 46 and 58. These examples assert no nine-row factorization.

## The rank conclusion

Suppose a dependence of the eighteen columns held through order 29. In its polynomial pair $P,Q$, neither polynomial can vanish identically because $A,B$ are units. Since their degrees are at most eight and the leading coefficients of the series are nonzero, $P,Q$ have the same vanishing order $s$ at zero. Cancel $t^s$. The new normalized approximation then has degree at most $8-s$ and matches through first-row degree $59-2s$. For $s=0$ use the degree-eight obstruction at 59. For $1\le s\le3$ use the degree-seven obstruction at 47. For $4\le s\le8$ use the degree-four obstruction at 43. In each case the required horizon is reached, a contradiction.

## Reproduction

Run **python3 -I replay.py** from this directory with Python 3 and a C++17 compiler named **g++**. It checks both fields and polynomial reconstruction methods for all three rows of the table, the prime and determinant bounds, and the two exact positive ghost examples. The finite search and interpolation are independent of the signed degree-136 donor.
