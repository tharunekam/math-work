# One-sided excess with small containing part

Assume the normalized coefficient-eight square-cover reduction has a support-minimal stationary counterexample, all strictly positive excess is in part \(B\), and its full mass satisfies \(B\le2\). Then
\[
\boxed{A>4}.
\]
This allows arbitrarily many vertices and arbitrarily many vertices of positive excess in \(B\). Combined with ONE_SIDE_EXCESS_THREE.md and active domination, it implies that **each part of every six-strictly-active counterexample contains a vertex with \(U>1\)**.

In fact every vertex receives from a strictly active vertex. Thus the two part masses are strictly less than the opposite numbers of strictly active vertices. Each side has at least two strictly active vertices: a lone active vertex pointing to the entire opposite part could receive from none of it. For the \(3+3\) split, one-sided excess already contradicts the strict bound that opposite mass exceeds three. For the \(2+4\) split, a one-sided excess would have to lie on the side of full mass below two, since the excess-free opposite mass must exceed three. The present bound forces that opposite mass to exceed four, contradicting its four-vertex active domination. All choices of the induced six-vertex orientation are covered.

## Reduction to a scalar inequality

The earlier one-sided bound permits \(3\le A\le4\) for a contradiction. Write \(Z=Z_A+Z_B\in(0,1/2)\), \(k=Z_A/Z\), \(x=D_A/Z\), \(y=D_B/Z\). The side-cost inequalities give
\[
1/3\le k\le2/3,\quad 0\le x\le2k-2/3\le k,\quad 0\le y\le4/3-2k.
\]
Set \(L=1-Z+Z[1+(A-2)k-y]/A\). The excess-free \(A\)-row identity gives
\[
4(L+W_B/A)^2+2Z^2k^2\le 8Q+2A Z x.
\tag{1}
\]
For its outgoing cover bound, use \(8Q\le Zm+6J_B\), where \(m=2-3(x+y)\). For its incoming cover bound, use INCOMING_PATH_MOMENT.md. With \(B-1\le1\), nonnegative side missing masses, and sidewise weighted Cauchy on the third moment, it yields
\[
8Q/Z\le I=4-6k-3y+(A-1)(6k-2-3x)+6Zk(1-k)-3x^2/k-3y^2/(1-k).
\]
Interpolate with \(\lambda=2/5\) times the outgoing and \(1-\lambda\) times the incoming bound. Young's inequality and the resource bound \(J_B^2\le (A-1)(D_A-D_A^2/Z_A)W_B\) absorb \(6\lambda J_B-8L W_B/A\). Dividing (1) by \(Z\) then requires
\[
0\le G=\lambda m+(1-\lambda)I+2Ax-2Zk^2-4L^2/Z+
 \frac{9A(A-1)}{50L}(x-x^2/k).
\tag{2}
\]

## The maximal residual

1. **Increase \(Z\) to \(1/2\).** Write \(L=1-cZ\) with \(0\le c\le1\). The term \(6(1-\lambda)Zk(1-k)\) increases, and the nonnegative last term of (2) increases. The difference between \(4L^2/Z+2Zk^2\) and its half-mass value is
   \((1-2Z)(4/Z-2c^2-k^2)\ge0\). All other terms are independent of \(Z\).

2. **Decrease \(y\) to zero.** At this value of \(Z\), set \(L=[A+1+(A-2)k-y]/(2A)\), \(h=9A(A-1)/(50L)\). Then
\[
G=4/5+\tfrac35[4-6k+(A-1)(6k-2)+3k(1-k)]
 -3y-\tfrac95y^2/(1-k)-k^2-8L^2
 +\tfrac{A+3}{5}x-\tfrac95 x^2/k+h(x-x^2/k).
\]
We have \(1/2\le L\le5/6\). Let \(L_0,h_0\) correspond to \(y=0\). The advantage from decreasing \(L\) is
\(8(L_0^2-L^2)=4y(L_0+L)/A\le(20/9)y\). The resource increase is \(h-h_0=9(A-1)y/(100LL_0)\le27y/25\). Its coefficient is \(x-x^2/k\le k/4\le1/6\). Their combined advantage is strictly less than \(3y\) for \(y>0\). Thus \(G(y)\le G(0)\).

3. **Increase \(A\) to four.** With \(y=0\) write \(L_A=(1+k)/2+(1-2k)/(2A)\). We have \(h_A\le h_4\), since
\[
32A(L_A-A L_4/4)=(4-A)[(5+2k)A+4-8k]\ge0.
\]
The terms \((A+3)x/5\) and \((3/5)(A-1)(6k-2)\) are nondecreasing. When \(k\le1/2\), \(L_4\le L_A\), so the variance term increases too. For \(k\ge1/2\), the possible loss is
\(8(L_4^2-L_A^2)=(4-A)(2k-1)(L_4+L_A)/A\le(5/27)(4-A)\).
The gain in the second term alone is at least \((3/5)(4-A)\). Hence \(G_A\le G_4\).

4. **Optimize the last two variables.** For \(A=4\) set \(h=432/[25(5+2k)]\). The remaining expression is
\[
C(k)+(7/5+h)x-(9/5+h)x^2/k,\quad C(k)=-141/40+13k/2-33k^2/10.
\]
Maximizing the concave quadratic over all real \(x\) gives
\[
C(k)+\frac{k(7/5+h)^2}{4(9/5+h)}.
\]
Both terms increase on \([1/3,2/3]\). For \(k_2\ge k_1\), the difference of the first equals \((k_2-k_1)[13/2-(33/10)(k_2+k_1)]\ge0\). For the second, the reciprocal \(1/(9/5+h)\) increases. Its numerator is a positive linear combination of \(k,\ k/(5+2k),\ k/(5+2k)^2\), each increasing. For the last assertion the cross-multiplied difference is \((k_2-k_1)(25-4k_1 k_2)\). At \(k=2/3\) the residual becomes
\[
-\frac{761171}{24521400}-\frac{6453}{950}
 (x-1961/6453)^2<0.
\]
This contradicts (2).

## Independent endpoint algebra

The companion Lean source clears the final discriminant denominator with \(s=2-3k\in[0,1]\) and the exact positive identity
\[
81\{5(5+2k)[45(5+2k)+432](141-260k+132k^2)
 -2k[35(5+2k)+432]^2\}
 =2283513+70738326s+14193960s^2+3711720s^2(1-s)+118800s^4.
\]
Completing the square gives the endpoint exclusion for every \(k\in[1/3,2/3]\) and all real \(x\), independently of the monotonicity argument in step 4. The source also states the terminal rational square identity and the \(Z\)-endpoint comparison. Its checker receipt is tracked separately.
