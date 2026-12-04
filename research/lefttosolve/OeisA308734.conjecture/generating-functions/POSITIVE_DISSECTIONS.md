# Positive dissections for the restricted four-square series

Put
$$
 Z_1(q)=\sum_{x\ge0}q^{x^2},\quad Z=Z_1^2,\quad
 P_p(q)=\sum_{a,b\ge0}q^{4^ap^{2b}}\quad(p=3,5),\quad F=P_3P_5 Z.
$$
Then $[q^n]F$ counts the ordered natural-number sextuples in the registered predicate. In particular $F(0)=F(1)=0$ and $F(2)=1$ when series names with integer arguments denote coefficients. A zero free coordinate is included once; the two restricted coordinates are always strictly positive.

## Separating one prime at a time

Let $D(q)=\sum_{a\ge0}q^{4^a}$, and $A_p(q)=\sum_{b\ge0}q^{p^{2b}}$. Separating each exponent at zero gives two positive identities
$$
 P_p(q)=P_p(q^4)+A_p(q)=P_p(q^{p^2})+D(q).
$$
They also give $P_p(q)+P_p(q^{4p^2})=P_p(q^4)+P_p(q^{p^2})+q$ by adding back the overlap. The first two forms preserve positivity without subtraction.

One may group each restricted coordinate with one free coordinate: $F=H_3H_5$ with $H_p=P_p Z_1$. Both $H_p(4m)=H_p(m)$, since a binary sum of squares divisible by 4 has both coordinates even. Similarly $H_3(9m)=H_3(m)$, and $H_3(m)=0$ if $3\parallel m$. The first coordinate in $H_5$ is a unit modulo 3, so $H_5(m)=0$ for $3\mid m$.

A second grouping pins the second restricted square $V=4^c25^d$. Write $G_3=P_3 Z$. Then $F(n)=\sum_{V\le n}G_3(n-V)$, with one term per exponent pair. Direct multiplication gives the positive identity
$$
 G_3(q)=G_3(q^9)+D(q)Z(q)+P_3(q^9)\bigl(Z(q)-Z(q^9)\bigr).
$$
Here $Z(q)-Z(q^9)$ counts those free pairs whose coordinates are not both multiples of 3. Its support avoids all multiples of 3. Consequently for $3\mid m$ there is an exact coefficient recursion
$$
 G_3(m)=[q^m]DZ+\boldsymbol{1}_{9\mid m}G_3(m/9).
$$
For $n\equiv1\bmod3$ every summand $m=n-V$ enters this recursion. If $v_3(m)$ is even, continued division terminates at a 3-adic unit where the last, uncontracted series need not vanish. The branch $[q^m]DZ$ also has holes, for example at $m=70$ since $70-1,70-4,70-16,70-64$ all have odd 3-adic valuation.

## Positive dissection modulo 8

With $t=q^8$ define the shifted series
$$
 A(t)=\sum_{b\ge0} t^{(9^b-1)/8},\qquad
 B(t)=\sum_{d\ge0} t^{(25^d-1)/8},\qquad
 \psi(t)=\sum_{j\ge0}t^{j(j+1)/2}.
$$
They satisfy $A(t)=1+tA(t^9)$ and $B(t)=1+t^3B(t^{25})$. Splitting each coordinate into odd, twice odd, and divisible by 4 gives
$$
\begin{aligned}
 P_3(q)&=qA(t)+q^4A(t^4)+P_3(t^2),\\
 P_5(q)&=qB(t)+q^4B(t^4)+P_5(t^2),\\
 Z_1(q)&=q\psi(t)+q^4\psi(t^4)+Z_1(t^2).
\end{aligned}
$$
The zero root is in the last term of the third line. Multiplication supplies all eight residue classes as sums of products with nonnegative coefficients. For $C(k)=F(8k+7)$ exactly three odd squares and one square $4\bmod8$ are required. The three positive branches are therefore
$$
 \sum_{k\ge0}C(k)t^k
 =2A(t)B(t)\psi(t)\psi(t^4)
   +\bigl(A(t^4)B(t)+A(t)B(t^4)\bigr)\psi(t)^2 .
$$
The first term includes both orders of the free squares; the last two terms have a distinguished even restricted square. Another consequence is $F(4m)=F(m)+[q^{4m}]A_3(q)A_5(q)O(q)^2$, where $O(q)=q\psi(q^8)$ counts positive odd roots. This gives the exact all-odd correction at $4m$, which vanishes if $m$ is even.

## A single divisor-sum kernel for the hard class

Set $g(k)=[t^k]\psi(t)^2$ and $h(k)=[t^k]\psi(t)\psi(t^4)$, both zero for negative indices. For $k\ge0$ the binary square counts are
$$
 g(k)=\tfrac14 r_2(4k+1)=\sum_{d\mid4k+1}\chi_4(d),\qquad
 h(k)=\tfrac18 r_2(8k+5)=\tfrac12 g(2k+1).
$$
Here $r_2$ counts signed ordered coordinates. In the first identity $8k+2$ is a sum of two odd squares, so dividing its coordinates' sum and difference by 2 bijects signed pairs with those at $4k+1$. An ordered nonnegative triangular pair contributes four sign choices. In the second identity one square is odd and the other is four times an odd square; there are eight sign and order choices. The same signed count gives Gauss' duplication identity $\psi(t)^2=\varphi(t)\psi(t^2)$ with $\varphi(t)=\sum_{z\in\mathbb Z}t^{z^2}$, by writing $4k+1=(2z)^2+(2v+1)^2$.

In particular $g(9k+2)=g(k)$ and $h(9k+5)=h(k)$. The divisor formula also gives $g(5k+1)>0$ if and only if $g(k)>0$, with $g(5k+1)\ge g(k)$, since multiplication of $4k+1$ by 5 increases its good-prime exponent. Writing $a_b=(9^b-1)/8$, $b_d=(25^d-1)/8$, the exact hard coefficient uses just $g$:
$$
 C(k)=\sum_{b,d\ge0}\left[
 g\!\left(2(k-a_b-b_d)+1\right)
 +g(k-4a_b-b_d)+g(k-a_b-4b_d)\right].
$$

## Which digit lifts close?

The contractions of the free kernel alone do not give a recurrence for every $C(k)$. In a 9-dissection the 5-tower splits by a growing exponent period. Indeed $25^d$ has period $3^{2e-1}$ modulo $9^e$, since $v_3(25^d-1)=1+v_3(d)$ for $d>0$. Similarly $9^b$ has period $2\cdot5^{2e-1}$ modulo $25^e$: divisibility by 5 requires $b=2h$, and $v_5(81^h-1)=1+v_5(h)$. Division by 8 in the shifted exponents does not alter either period. Thus repeatedly sectioning one tower in the other tower's base refines exponent congruences without preserving a fixed list of original states automatically.

The proposed inequalities $C(dk+r)\ge C(k)$ fail for every digit in each of the radices $d=9,25$. For example $C(6)=15$, whereas $C(54)=13$ and $C(57)=11$. The accompanying exact integer-coefficient computation supplies one counterexample per digit. This tests pointwise coefficient domination; weaker support implications could in principle hold.

Pure kernel contraction to a finite table also has a counting limitation. Suppose a proposed strategy could produce only residuals of the shape $cz^2 s$, where $c$ ranges over a fixed finite positive set and all prime factors of $s$ come from a fixed finite set $P$ (including, for instance, 2, 3 and 5). The number of such residuals up to $X$ is $O(\sqrt X)$ because $\sum_s s^{-1/2}=\prod_{p\in P}(1-p^{-1/2})^{-1}<\infty$. Including zero adds one. There are only $O((1+\log X)^4)$ choices of restricted exponent quadruples. The resulting sums have density zero. Consequently a strategy that uses only prime-scaling identities and terminates in finitely many cores, even allowing a square factor, cannot exhaust the pointwise target.

The identities above reduce and reorganize the question. They establish no all-input coefficient lower bound. A closing dissection would have to retain enough terminal binary norm values or obtain a genuinely additive relation between branches.

## Exact checks

The direct integer convolution in check_dissections.py checked the displayed Mahler and theta identities through $n=32,767$ and compared the class-7 coefficient formula independently through $k=4,095$. The vectorized integer calculation in check_digit_lifts.py evaluated the three class-7 branches through $k=2,500,000$ and recorded counterexamples to all 34 unconditional coefficient lifts. Its purpose is to test the recurrences, not to extend the previously verified representation range.
