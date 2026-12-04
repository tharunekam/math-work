# Effective height bounds for perfect-power coefficient ratios

Let $P_k(n)=\prod_{i=1}^k(n+i)$. A collision gives $aP_k(m)=bP_k(n)$ with reduced positive coefficients, $a<b$ and $ab\mid\operatorname{lcm}(1,\ldots,k)/k$. This note deals with $a=A^h,b=B^h$ for $h>1$ dividing $k$. It does not exclude the primitive ratios or prove the complete conjecture. The method is a direct polynomial-part argument of Runge type. No claim of priority for the method is made.

## Effective gap principle

Use the positive center $x=n+(k+1)/2$ for odd $k$. Set $F(X)=\prod_{j=-(k-1)/2}^{(k-1)/2}(X+j)$. For even $k$ use $x=2n+k+1$ and $F(X)=\prod_{j=1-k,3-k,\ldots,k-1}(X+j)$. Define $y$ likewise from $m$. The centered product is respectively $P_k(n)$ or $2^kP_k(n)$. Thus $A^h F(y)=B^h F(x)$.

Put $s=k/h$. There is a unique monic $G\in\mathbb Q[X]$ of degree $s$ for which
$$
R=G^h-F,\qquad r=\deg R<(h-1)s.
$$
To obtain the coefficient of degree $i=s-1,s-2,\dots,0$ of $G$, cancel the coefficient in degree $(h-1)s+i$ in $G^h-F$. Its dependence on the next unknown coefficient of $G$ has coefficient $h$. Because $F$ has simple roots and $h>1$, $R\ne 0$. Let $c$ denote the leading coefficient of $R$, $t=(h-1)s-r\ge1$, and let $T\ge1$ clear the denominators in $G$.

Choose rational $0<\varepsilon<1$ such that
$$
 ((1+\varepsilon)/(1-\varepsilon))^h<B/A.
$$
For any nonzero polynomial $p(X)=p_dX^d+\cdots+p_0$, require of $X_0\ge1$ that
$$
 \sum_{i<d}|p_i| X_0^i\le\varepsilon |p_d| X_0^d
 \quad(p=F,G,R).
$$
These tests, after division by $X_0^d$, remain true for every real $z\ge X_0$. Therefore $G(z)/z^s$ and $F(z)^{1/h}/z^s$ both lie in $[1-\varepsilon,1+\varepsilon]$. For the latter assertion, use the fact that taking a positive $h$-th root moves a positive number towards 1. Also $R(z)$ has the sign of $c$.

Write $U(z)=G(z)-F(z)^{1/h}$. Factoring the difference of $h$-th powers gives
$$
 U(z)=\frac{R(z)}{\sum_{j=0}^{h-1} G(z)^{h-1-j}F(z)^{j/h}}.
$$
It has fixed nonzero sign on this range and satisfies
$$
 C_-z^{-t}\le |U(z)|\le C_+z^{-t},\qquad
 C_-=\frac{|c|(1-\varepsilon)}{h(1+\varepsilon)^{h-1}},\quad
 C_+=\frac{|c|(1+\varepsilon)}{h(1-\varepsilon)^{h-1}}.
$$
The chosen epsilon gives $AC_+<BC_-$. Increase $X_0$ until also $X_0^t\ge TB C_+$. This is a terminating, explicit procedure involving rational arithmetic only.

Suppose $y>x\ge X_0$ gave an integral solution. Taking real positive $h$-th roots yields
$$
 AG(y)-BG(x)=A U(y)-B U(x).
$$
The two errors have the same sign, and
$A|U(y)|\le AC_+ y^{-t}< BC_- x^{-t}\le B|U(x)|$.
Consequently
$$
 0<|A U(y)-B U(x)|<B|U(x)|\le BC_+ x^{-t}\le 1/T.
$$
But the nonzero left side is the absolute value of an element of $T^{-1}\mathbb Z$, a contradiction. Hence **every positive increasing solution has $x<X_0$**. This proof holds for all $k,h,A,B$ meeting the hypotheses and does not assume a numerical search horizon.

## Exact determinations

The first omitted $n$ below is the first start whose center is at or beyond the proven bound. The verification exhausts all smaller $n\ge0$ and all $m>n$. Monotonicity of $P_k$ leaves at most one $m$ per $n$. Both product streams use the exact identity $P_k(u+1)=(P_k(u)/(u+1))(u+k+1)$. Every equality recorded by the stream is also checked by direct multiplication.

| $k$ | $b/a$ | $h$ | first impossible center $X_0$ | first omitted $n$ | all $(n,m)$, $m>n$ |
|---:|---:|---:|---:|---:|:---|
| 9 | 8 | 3 | 23 | 18 | none |
| 10 | 4 | 2 | 104304 | 52147 | none |
| 10 | 9 | 2 | 202813 | 101401 | none |
| 10 | 36 | 2 | 405625 | 202807 | none |
| 10 | 9/4 | 2 | 137913 | 68951 | (7,8) |
| 15 | 8 | 3 | 24044 | 24036 | none |
| 16 | 9 | 2 | 73129 | 36556 | (1,2) |
| 18 | 8 | 3 | 9294 | 4638 | none |

The two product solutions also meet the corresponding LCM equality and both have gap 1. No disjoint collision exists for any of these eight rows, regardless of the size of either center.

For a small standalone example, $k=9$ has
$$
 F=X^9-30X^7+273X^5-820X^3+576X,\quad
 G=X^3-10X,\quad R=27X^5-180X^3-576X.
$$
For $A=1,B=2,h=3$ take $\varepsilon=1/16$, $T=t=1$,
$C_-=2160/289$, $C_+=272/25$. The three polynomial coefficient inequalities hold at $X_0=23$, and $23\ge2C_+$. It remains to check only $0\le n<18$.

Reproduce all rows with `python3 runge_power_ratios.py`. The code uses only the Python standard library. The machine-readable output `runge_power_ratios.json` records the rational constants, cutoff, and positive increasing product solutions for each row.

## Scope of the technique

A perfect $h$-th power ratio with $h\mid k$ makes the two leading polynomial parts commensurable over the rationals and gives the fixed $1/T$ spacing in the proof. Outside this case the same elementary argument gives a difference of the form $G(y)-\alpha G(x)$ with irrational $\alpha$. These values need not have a positive fixed spacing: for example rational approximations already make $|u-\sqrt 2 v|$ arbitrarily small for integers $u,v$. The stated proof leaves those cases open. In particular it addresses none of the seven length-five ratios.

## Intersection with the reduced-denominator search

The separate determinant-strip method in `../search2/SCALE_WINDOW.md` and `../search2/complete_directions_v3.py` exhausts reduced directions with denominator at most a specified bound, for all admissible integral common scales. Once a Runge height bound is available, any surviving center would have reduced denominator at most its actual center, which is strictly below the Runge cutoff. Re-running the determinant-strip method with the individual cutoff minus one therefore gives full unbounded-height exclusion for the following 22 cases, including the eight checked independently by the product stream above.

| Length | Reduced coefficient ratios completely excluded for disjoint blocks |
|---:|:---|
| 9 | 8 |
| 10 | 4, 9, 36, 9/4 |
| 14 | 4, 9, 36, 9/4 |
| 15 | 8 |
| 16 | 9 |
| 18 | 4, 8 |
| 20 | 4, 9, 36, 9/4 |
| 21 | 8 |
| 22 | 4, 9, 36, 9/4 |

This exhausts all coefficient ratios satisfying the stated proper-power criterion for lengths from 1 through 25. Each list enumerates the ratios actually meeting that criterion, not all possible ratios for the given length. Each table row still has other admissible ratios. The highest first-impossible center among the 22 cases is 9,048,409,706,942,623, for length 22 and ratio 36.

Reproduce the individual cutoff computations and exact, targeted determinant-strip searches with `python3 power_ratio_cf_join.py`. The receipt records the input-source hash for the independently developed direction-and-scale routine. The power-ratio rows use the exact finite cutoff derived in this note.
