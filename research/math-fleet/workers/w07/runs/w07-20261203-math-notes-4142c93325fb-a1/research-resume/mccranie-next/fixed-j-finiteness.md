# Effective finiteness for each fixed \(j\)

**Theorem.** Fix a positive odd integer \(j\). Among three-prime solutions to McCranie's equation with \(M=p^2r^2\), \(d=(k+1)(p+r-1)-pr>0\), and

\[
 j=p+r-1-(k+2)d-3k,
\]

there are only finitely many \(k,p,r,q,e\), and they can be exhaustively determined. Neither \(k\) nor \(d\) is fixed. The [companion result](j-one-exclusion.md) eliminates every solution when \(j=1\). The present theorem does not decide all \(j\) at once or assert that any particular \(j>1\) admits a solution.

## The two equations used in the proof

As established in the [defect analysis](three-prime-defect-growth.md), \(1\le d\le k\),

\[
 D=\alpha k+\beta^2,\qquad
 \alpha=j(d+3)-3,\quad \beta=d+j,\qquad
 V(k)=(k+1)((k+2)d+3k+j)-d=pr.
\]

For \(e\ge5\), \(C=D/k\) satisfies \(k^{15}<2C^5\). Since \(d\le k\), for fixed \(j\) one has \(C\le(4j+(1+j)^2)k\). This explicitly bounds \(k\), hence \(d,p+r,M,q,e\). It suffices to consider \(e=1\). Then

\[
 D\mid P(k),\qquad
 P(X)=(X+1)V(X)^2-X+1,\qquad
 D\mid H_j(d)=\alpha^5P(-\beta^2/\alpha).
\]

For fixed \(j\), \(H_j\) is a polynomial of degree at most 12 in \(d\) with integer coefficients. Indeed \(\alpha,\beta\) have degree one, \(-\beta^2\) has degree two, and \(\alpha^2 V(-\beta^2/\alpha)\) has degree at most five. At each allowed odd \(d\), \(H_j(d)\) is odd, so it is nonzero. In particular, every fixed pair \(j,d\) bounds \(D\) and \(k\) effectively.

As in the \(j=1\) proof, put \(h=p-k-1\). The sum and product of \(h\) and \(r-k-1\) give the conic

\[
 F(k,h)=k^2+h^2-(d+1)kh+k-(2d+j-1)h-d=0,\qquad 0<h\le k. \tag{1}
\]

Its root changes are \(k'=(d+1)h-1-k\) and \(h'=(d+1)k+2d+j-1-h\). The value

\[
 F(x,x)=-(d-1)x^2-(2d+j-2)x-d<0\qquad(x\ge1)
\]

forces the replacement of the larger positive coordinate to be strictly below the other coordinate. Descending therefore reaches a nonpositive coordinate. A nonpositive \(h'=-s\) is impossible: for \(s\ge1\), \(F(k,-s)>0\), and \(s=0\) would give the even value \(d=k(k+1)\).

## Classification of the possible starting pairs

The first nonpositive coordinate consequently has the form \(k'=-s\) with \(h>0\), \(s\ge0\). Its equation is

\[
 d[(s-2)h-1]=-\{h^2+(s-j+1)h+s^2-s\}. \tag{2}
\]

* If \(s=0\), then \(2h+1\) divides \(h(h-j+1)\) and hence \(2j-1\), by multiplying the numerator by 4 and reducing modulo \(2h+1\). This bounds \(h,d\).
* If \(s=1\), then \(d=h+1-j+(j-1)/(h+1)\). For \(j>1\) there are finitely many possibilities. For \(j=1\) the resulting family \(h=d\) is already fully excluded.
* If \(s=2\), then \(d=h^2+(3-j)h+2\). This gives a polynomial family with \(h=t\) a positive odd integer, after imposing \(d>0\) and odd. Oddness of \(t\) also follows directly because \(3-j\) is even.
* If \(s\ge3\) and \((s-2)h-1>0\), then the expression in braces must be negative. Since \(s^2-s>0\), this forces \(h+s<j-1\), so there are finitely many possibilities. If \((s-2)h-1=0\), then \(s=3,\ h=1,\ j=11\). This single extra family allows \(d=t\) to vary.

The cases with finitely many \(d\) are already effective by \(D\mid H_j(d)\). Reversing descent in the remaining families, one starts from \(k_1=(d+1)h_1-1+s\), then alternates the two root changes to obtain the stages with \(k_i>h_i>0\). Each later stage increases \(k_i\) for admissible parameters. Replacing the larger coordinate is the unique descending move at every positive pair. Replacing the other coordinate is the unique ascending move.

## The family \(s=2\)

Here \(h_1=t,\ d=t^2+(3-j)t+2,\ k_1=(d+1)t+1\). At stage \(i\), \(k_i(t)\) is monic of degree \(4i-1\), by induction using the two root changes. Thus \(D_i(t)=\alpha k_i(t)+\beta^2\) has odd degree \(4i+1\) and positive leading coefficient \(j\). In contrast \(\deg H_j(d(t))\le24\). For all effectively sufficiently large \(t\), \(D_6(t)>|H_j(d(t))|\). This follows by bounding the real roots of the two polynomials \(D_6\pm H_j(d(t))\), both with positive leading term. All later stages are larger. For any finite set of smaller \(t\), use the bound for fixed \(d\).

It remains to bound the possible parameters for each of stages 1 through 5. The odd-degree polynomial \(D_i\) has a real zero. At any real \(t\), not just at admissible integers, formula (1) and the root changes furnish real numbers

\[
 p=k_i+1+h_i,\qquad r=k_i+1+(k_i+2)d+k_i+j-1-h_i.
\]

Their sum gives the prescribed \(w=p+r-1\) identically, and their product satisfies \(pr+F(k_i,h_i)=V(k_i)\) by direct expansion. Since the mutations preserve \(F=0\) as a polynomial identity, these explicit real polynomials satisfy \(M=(pr)^2,\ S=(p^2+p+1)(r^2+r+1),\ D_i=(k_i+1)M-k_iS\) and \(P_i=P(k_i)=(k_i+1)M-k_i+1\). The combination

\[
 D_i(M-1)+P_i(S-M)=(M+1)S-2M
\]

cannot vanish simultaneously with \(D_i=0\). Indeed \(x^2+x+1\ge|x|\) for every real \(x\), with equality only at \(x=-1\). For \(pr\ne0\) the right side is at least \(|pr|(|pr|-1)^2\), with equality to zero possible only for \(p=r=-1\). Then \(D_i=1\). For \(pr=0\), the right side is \(S>0\). This proves that \(P_i\) does not vanish at any real root of \(D_i\), and \(D_i\) therefore does not divide \(P_i\) in \(\mathbb Q[t]\).

Polynomial division now bounds the parameter effectively. Clear the denominators in the quotient and remainder to write \(L P_i=B D_i+R\) with \(L>0\) an integer, \(B,R\in\mathbb Z[t]\), \(R\ne0\), and \(\deg R<\deg D_i\). For sufficiently large \(t\), \(0<|R(t)|<D_i(t)\), contradicting \(D_i(t)\mid P_i(t)\). An explicit cutoff follows from root bounds for \(R,D_i+R,D_i-R\). This applies separately to each of the five stages.

## The exceptional family \(j=11,\ s=3,\ h_1=1\)

Here \(d=t\) is positive odd and \(k_1=t+3\). At stage 1 one has \(D_1(t)=12t^2+85t+211\). For \(i\ge2\), \(D_i\) has degree \(2i\) and leading coefficient 11. Just as above, stage 7 eventually exceeds \(|H_{11}(t)|\), which has degree at most 12. Among stages 1 through 6 only \(i=2,4,6\) give odd \(k_i(t)\) at odd \(t\). The following modular evaluations show that \(D_i\) does not divide \(P_i\) over \(\mathbb Q[t]\).

| Stage | Prime \(\ell\) | \(t\bmod\ell\) | \(D_i(t)\bmod\ell\) | \(P_i(t)\bmod\ell\) |
|---|---:|---:|---:|---:|
| 2 | 3 | 1 | 0 | 1 |
| 4 | 7 | 3 | 0 | 2 |
| 6 | 3 | 1 | 0 | 1 |

If divisibility over \(\mathbb Q[t]\) held, polynomial long division would put the quotient in \(\mathbb Z[1/11][t]\), since the leading coefficient of \(D_i\) is 11. Reduction modulo \(\ell\ne11\) would contradict the table. The same nonzero-remainder argument therefore bounds \(t\) for every remaining stage.

All reductions, polynomial divisions, and univariate real-root bounds are effective, proving the theorem. In particular, an infinite sequence of distinct solutions in this branch would have to leave every bounded set of \(j\), as well as every bounded set of \(k\). No priority claim is made.
