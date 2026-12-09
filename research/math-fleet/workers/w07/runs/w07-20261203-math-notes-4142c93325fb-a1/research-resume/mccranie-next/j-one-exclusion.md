# Excluding the entire \(j=1\) family

Use the notation of the [three-prime defect proof](three-prime-defect-growth.md). In the case \(M=p^2r^2\) and \(d=(k+1)(p+r-1)-pr>0\), there are positive odd integers \(d,j\) with

\[
 1\le d\le k,\quad w=p+r-1=(k+2)d+3k+j,\quad
 D=k[j(d+3)-3]+(d+j)^2.
\]

**Theorem.** No three-prime solution to McCranie's equation has \(j=1\). In particular \(j\ge3\) in the stated case, even when \(d\) is unbounded. For every three-prime solution, including all exponent patterns, it follows that \(D\ge9k+16\) and \(q<(k+1)M/(9k+16)<M/9\).

## A quadratic with two integer root changes

Suppose \(j=1\). Then \(D=kd+(d+1)^2\), so \(C=D/k\le5d\le5k\). An Euler exponent \(e\ge5\) would satisfy \(k^{15}<2C^5\le2\cdot5^5 k^5\), impossible since \(k\ge3\). Thus \(e=1\). The case \(d=1\) was excluded in the preceding proof using the prime 4327.

Write \(h=p-k-1\). The inequalities \(k+1<p<2(k+1)\) give \(1\le h\le k\). From the formulas for \(w\) and \(v=pr=(k+1)w-d\),

\[
 h+(r-k-1)=(k+2)d+k,\qquad h(r-k-1)=k(k+1)-d.
\]

Thus

\[
 F(k,h)=k^2+h^2-(d+1)kh+k-2dh-d=0. \tag{1}
\]

The root changes in \(k\) and in \(h\) are the integer involutions

\[
 k'=(d+1)h-1-k,\qquad h'=(d+1)k+2d-h.
\]

For \(x\ge1\), \(F(x,x)=-(d-1)x^2-(2d-1)x-d<0\). If \(k>h>0\), this implies \(k'<h\), since the quadratic in \(k\) is monic and negative at \(h\). If \(h>k>0\), it similarly implies \(h'<k\). Positive equal coordinates cannot solve (1). Repeatedly replacing the larger coordinate therefore reaches a nonpositive coordinate.

If \(h'=-s\) with \(s\ge1\), every term of \(F(k,-s)=k^2+[(d+1)s+1]k+s^2+2ds-d\) is positive after grouping \(2ds-d\). If \(h'=0\) one gets \(d=k(k+1)\), contrary to odd \(d\). Hence the first nonpositive coordinate is \(k'=-s\). Its equation is

\[
 h^2+[(d+1)s-2d]h+s^2-s-d=0.
\]

For \(s\ge3\) the left side is at least \(1+(d+3)+6-d>0\). For \(s=0\) one would have \((2h+1)\mid h^2\), contradicting \(h>0\) and \(\gcd(h,2h+1)=1\). For \(s=1\) the equation factors as \((h+1)(h-d)=0\). For \(s=2\) it gives \(d=(h+1)^2+1\). These are all the possibilities.

Reversing the descent gives two exhaustively specified chains. At a stage we retain the orientation \(k>h>0\). Between stages the two changes occur in order

\[
 h_{\rm new}=(d+1)k+2d-h,\qquad
 k_{\rm new}=(d+1)h_{\rm new}-1-k.
\]

Both new larger coordinates strictly increase their predecessor, since \(d\ge3\). The other root change at each step returns to the previous pair. The first positive stages are

| Family | Integer parameter | \(d\) | \(h_1\) | \(k_1\) |
|---|---|---|---|---|
| A | odd \(t\ge3\) | \(t\) | \(t\) | \((d+1)t\) |
| B | odd \(t\ge1\) | \((t+1)^2+1\) | \(t\) | \((d+1)t+1\) |

Hence every candidate appears in one of these chains.

## The full Euler equation bounds the chain and its parameter

Let \(D_i(t)=d\,k_i(t)+(d+1)^2\). The earlier resultant argument gives \(D_i(t)\mid H(d)\), where the coefficients of the monic degree-twelve polynomial \(H\), listed from degree twelve to degree zero, are

\[
 1,\ 9,\ 43,\ 138,\ 325,\ 585,\ 818,\ 891,\ 752,\ 477,\ 216,\ 63,\ 9 .
\]

Explicitly, \(H(d)=-d^5P(-(d+1)^2/d)\) with \(P(X)=(X+1)[(X+1)((X+2)d+3X+1)-d]^2-X+1\). In particular \(H(d)>0\) for \(d>0\).

In both families \(D_6(t)>H(d(t))\) throughout the allowed range. One exact polynomial check suffices for each family. Every coefficient of \(D_6(t_0+x)-H(d(t_0+x))\) is positive, with minimum coefficient 1, for \(t_0=3\) in A and \(t_0=1\) in B. Later stages increase \(k_i\) and hence \(D_i\). Thus only the first five stages need testing, and parity of \(k_i\) eliminates five of those ten rows.

For each surviving row reduce \(H(d(t))\) modulo the monic polynomial \(D_i(t)\) to obtain the integral remainder \(R_i(t)\). The integer \(\operatorname{Res}_t(D_i,R_i)\) is an integral polynomial combination of \(D_i,R_i\), by the adjugate of their Sylvester matrix. Thus any positive \(D_i(t)\) dividing \(H(d(t))\) must divide the absolute resultant in the table. The polynomial \(D_i(t)\) increases on the allowed range, as every coefficient of \(D_i(t_0+x)\) is positive. The last two columns accordingly cover every odd \(t\) to be checked.

| Family and stage | Absolute resultant | Largest odd \(t\) with \(D_i(t)\le|\operatorname{Res}|\) | Number of \(t\) |
|---|---:|---:|---:|
| A2 | 1239397 | 15 | 7 |
| A4 | 84516507361537 | 33 | 16 |
| B1 | 1349563 | 15 | 8 |
| B3 | 12620031313250356228 | 27 | 14 |
| B5 | 3446843007192267457902813003569259427943 | 75 | 38 |

In each of the 83 listed cases, direct integer division gives \(H(d(t))\bmod D_i(t)\ne0\). This excludes the full \(j=1\) family without any primality assumption on the candidate Euler factor. The [standalone exact certificate](verify_j_one.py) constructs the polynomials from the two seeds, verifies the coefficient inequalities, computes the five resultants using exact rational arithmetic and reproduces all 83 remainder tests.

## Consequence for every three-prime solution

The defect analysis established \(r\ge11,\ p\ge k+2\). If \(d<0\), then \(D>M/[(p-1)(r-1)]>pr\ge11(k+2)>9k+16\). If \(d>0\), then \(a=2\), and \(b\ge4\) implies \(D>r^{b-1}\ge r^3>9k+16\). The remaining case is the one just treated, where \(j\ge3\), \(d\ge1\), and \(D=k[j(d+3)-3]+(d+j)^2\ge9k+16\). Thus \(q<(k+1)M/(9k+16)<M/9\) in all cases. The open region still includes \(d,j\) both unbounded and other ordinary exponent patterns. No priority claim is made.
