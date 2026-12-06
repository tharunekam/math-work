# A uniform bound on the multiplicity of every exceptional velocity

Consider an exact one-variable polynomial identity of the [factorial-moment problem](FourPositiveHeights.md), with \(k>0\) moving ordinary marks and \(j>0\) moving exceptional marks. Their integral velocities are positive. Actual marks are powers of two at distinct positive integer exponents on either side, and \(C,B\) denote the arbitrary fixed ordinary and exceptional bases. Let \(h\) be the maximum multiplicity of one exceptional velocity, and \(\Sigma S\) the set of ordinary subset degrees. Then, with \(D=\lfloor\log_2(k+1)\rfloor+\lfloor\log_2(j+3)\rfloor-1\),
\[
 h\le(k+1)(1+\lfloor\sqrt{8D+3}\rfloor),\qquad j^2\le 2h(|\Sigma S|-1).
\]
Also, if \(j\ge k+1\), then \(|\Sigma S|\le\alpha^k\), where \(\alpha=2(15/16)^{1/16}<2\). In particular if an unbounded positive collision cell has full cardinalities \(m,n\), including its fixed marks, then
\[
 \limsup_{n\to\infty}m^{1/n}\le\sqrt{\alpha}<\sqrt2.
\]
These statements restrict families of prospective counterexamples without imposing parity, adjacency or spacing. They do not exclude isolated finite coincidences.

## Exact 2-adic valuation of the polynomial

For a moving side with parameter \(d=1\) or \(3\), marks \(2^{a_i}X^{v_i}\), and fixed base \(F\), form \(P(X)=\sum_s p_sX^s\). For real \(t\) define \(G(t)=\min_{p_s\ne0}(v_2(p_s)-st)\). The contribution from a subset \(I\) of \(q\) movers has coefficient \((d)_qW_{d+q}(F)2^{\sum_{i\in I}a_i}\), with odd fixed-base moment. If \(t\) is irrational, the \(a_i-v_it\) are distinct: equal velocities have distinct actual exponents and different velocities can tie only at a rational \(t\). The first \(q\) in their increasing order uniquely minimize the cost in size \(q\). These subsets are nested, so their total velocities increase strictly as \(q\) increases. Adding the integers \(v_2((d)_q)\) still cannot give a tie between two sizes at irrational \(t\). Thus the unique global minimum survives when like degrees are collected. The same equality between \(G\) and the raw subset minimum extends to rational \(t\) by continuity of finite minima of affine functions.

The digit identity \(v_2((d)_q)=q+\operatorname{pc}(d-1)-\operatorname{pc}(d-1+q)\), with \(\operatorname{pc}\) the binary digit sum, gives a piecewise-linear comparison. Let \(F_S(t)=\sum\min(0,a_i+1-v_it)\), and analogously \(F_T\) for the exceptional marks. On the ordinary side \(F_S-L_S\le G\le F_S\) with \(L_S=\lfloor\log_2(k+1)\rfloor\). On the exceptional side \(F_T-L_T\le G\le F_T\) with \(L_T=\lfloor\log_2(j+3)\rfloor-1\). Indeed the smallest nonnegative integer of binary digit sum \(s\) is \(2^s-1\). The polynomials agree, so the range of \(F_T-F_S\) is contained in \([-L_S,L_T]\), an interval of width \(D\).

## A concave chord and the number of different subset sums

Fix one exceptional velocity \(w\) and use coordinate \(u=wt\). Its hinges now have distinct integer centers \(x=b_i+1\) and unit slope drops. The ordinary function is affine on at most \(k+1\) intervals; assign every endpoint to either neighboring interval, since its closure is also affine. If the chosen class has centers \(x_1<\cdots<x_s\) in one interval, then at the midpoint of \(x_1,x_s\) its \(i\)th hinge exceeds its endpoint chord by \(\min(x_i-x_1,x_s-x_i)/2\). All other exceptional hinges contribute nonnegatively. The chord excess is at most \(D\) since the ordinary function is affine there. For \(s\ge2\) this gives
\[
 D\ \ge\ \tfrac12\sum_{i=1}^s\min(i-1,s-i)=\tfrac12\lfloor(s-1)^2/4\rfloor .
\]
Thus \(s\le1+\lfloor\sqrt{8D+3}\rfloor\), proving the multiplicity bound.

Split the exceptional multiset into \(h\) layers, each with distinct positive velocities. A layer of size \(d\) has at least \(1+d(d+1)/2\) subset sums: when appending its largest number \(v\), the previous total \(M\) gives the \(d\) distinct new sums \(M+v,M+v-w\) for each former mark \(w\), all above \(M\). Nonempty finite subsets of the line satisfy \(|A+B|\ge|A|+|B|-1\). Summing over layers of sizes \(d_i\) and applying Cauchy's inequality gives \(|\Sigma T|\ge1+\frac12\sum_i d_i(d_i+1)\ge1+j^2/(2h)\). Positivity gives \(\Sigma T=\Sigma S\).

## An exponential saving from equal pair sums

Assume \(j\ge k+1\). The [odd-part equality at the top degree](LogarithmicVelocityRank.md) implies \(3\mid W_{k+1}(C)\), since the interval from \(k+1\) through \(j+2\) contains a multiple of three. If \(k\equiv0\bmod3\), that moment is \(W_1(C)=W_3(B)\equiv1\bmod3\); if \(k\equiv2\bmod3\) it is likewise 1. Hence \(k\equiv1\bmod3\), and \(W_{k+1}(C)\equiv1+2\sum_{a\in C}2^a\) forces the fixed ordinary weight sum to be 1 modulo 3. The [signed pair identity](SevenMoving.md) consequently holds for these arbitrary \(k\): \(e_2(\epsilon_iX^{v_i})=0\bmod3\) with \(\epsilon_i=2^{a_i}\bmod3=\pm1\). Every unordered pair therefore has a different unordered pair of the same sum.

Choose a maximal disjoint collection of two types of relation: two equal velocities, or two disjoint pairs with equal sums. If \(u\) indices are used and \(r=k-u\) remain, the remaining velocities are distinct and all their unordered pair sums are distinct. Each of their \(\binom r2\) pairs needs a competitor meeting the used indices, and one competitor cannot serve two different remaining pairs. Hence \(\binom r2\le ur+\binom u2\). Here \(u>0\), since [the one-sided endpoint bound](RecessionCardinality.md) gives \(k\ge7\). For \(r\ge3u+1\) that inequality fails. Thus \(u\ge k/4\), giving at least \(k/16\) disjoint relations. The two types consume two or four marks with at most 3 of 4 or 15 of 16 distinct subset sums. Multiply their numbers of choices and apply the trivial bound to the other marks to obtain \(|\Sigma S|\le2^k(15/16)^{k/16}\).

## Consequences for full cardinalities

We already have \(j+1\le2^k\), so \(D=O(k)\) and \(h=O(k^{3/2})\). For \(j\ge k+1\), the two bounds give \(j\le O(k^{3/4})\alpha^{k/2}\), with absolute constants. For \(j\le k\), the [full cardinality comparison](RecessionCardinality.md) directly yields \(m<7(n+2)\); in general it yields \(m<7(n+2)^{j/k}\).

As \(j\to\infty\), either \(k\ge(\log j)^2\), or \(\log k=O(\log\log j)\). In either case \(j/k\le(\frac12\log\alpha+O(\log\log j/\log j))j/\log j\). For \(j\le\sqrt n\) the resulting \(\log m\) is \(o(n)\) already from \(j/k\le\sqrt n\). For \(j>\sqrt n\), use the monotonicity of \(j/\log j\) and \(j\le n\), giving \(\log m\le(\frac12\log\alpha+O(\log\log n/\log n))n\). This proves the claimed limit superior. For a fixed \(m,n\) outside the resulting family bounds the [explicit finite-height decision](FourPositiveHeights.md) applies.

The original adjacent-support problem is due to @kamijyojapan, with predecessor work by @RoaringRagnar, @YizhiJiao and @jknollm. [Executable checks](verify-velocity-multiplicity.cjs) · [Exact results](velocity-multiplicity-check.json)
