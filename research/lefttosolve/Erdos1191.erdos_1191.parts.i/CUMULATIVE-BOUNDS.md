# Erdős 1191(i). A barrier for cumulative difference estimates

For a set of positive integers \(A\), put \(A(x)=|A\cap[1,x]|\). The target is the universal assertion
\[
\liminf_{x\to\infty} A(x)\sqrt{\log x/x}=0
\]
for infinite Sidon sets. The known upper bound \(2/\sqrt{\log 2}\) for this liminf allows positive values. Erdős's 1980 formulation asks whether the corresponding limsup involving the increasing enumeration is infinite. His prize concerns the questions surrounding two displayed formulas. Cilleruelo's explicit infinite Sidon sequence has counting exponent \(\sqrt2-1<1/2\), so its critical normalized counting function tends to zero. [Erdős, printed p. 98](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=10) · [O'Bryant, arXiv:2606.28651](https://arxiv.org/abs/2606.28651) · [Cilleruelo, arXiv:1209.0326](https://arxiv.org/abs/1209.0326) · [Erdős Problems 1191](https://www.erdosproblems.com/1191)

## An explicit example

Let \(P_A(H)\) count all pairs \(a<b\) in \(A\) with \(b-a\le H\). For a Sidon set, distinct pairs have distinct positive differences. Hence \(P_A(H)\le H\) for every integer \(H\ge1\).

For every even integer \(D\ge8\), there is an explicit set \(B_D\) whose differences have greatest common divisor one and which satisfies
\[
P_{B_D}(H)\le 8H/D\quad(H\ge1),\qquad
\lim_{x\to\infty} B_D(x)\sqrt{\log x/x}=2/\sqrt D>0.
\]
Thus the cumulative Sidon inequality, even with an arbitrarily small fixed coefficient, permits a positive critical limit. This example also satisfies all the inequalities obtained by weighting differences with a nonnegative, nonincreasing, finitely supported function. The example has repeated differences.

Take \(g_j=j\lceil\log(j+1)\rceil\), \(a_n=\sum_{j=1}^n g_j\) for \(n\ge1\), and \(S=\{a_n:n\ge1\}\). Write \(B_D=\{1\}\cup D S\). All logarithms here are natural.

**Counting the pairs.** For \(H\ge3\), write a pair of indices as \(n,n+k\) with \(k\ge1\).

- If \(n\le\sqrt H\), the gap is at least \(\sum_{j=1}^k j\ge k^2/2\). The number of such pairs is at most \(\sqrt{2}H\).
- If \(n>\sqrt H\), the gap is at least \(kn\log n>\frac12kn\log H\). Also it exceeds \(n\), so a qualifying pair has \(n\le H\). Summing the upper bound \(2H/(n\log H)\) for the number of choices of \(k\) gives at most \(2H(1+\log H)/\log H\le4H\).

Consequently \(P_S(H)\le6H\). This also holds for \(H=0,1,2\), since the first gap is \(g_2=4\) and the gaps increase. Dilation gives \(P_{DS}(H)=P_S(\lfloor H/D\rfloor)\le6H/D\). Pairs contributed by the extra point \(1\) satisfy \(Da_n\le H+1\). As \(a_n\ge n\), their number is at most \((H+1)/D\le2H/D\).

**Growth and repeated differences.** We have \(g_j\sim j\log j\), whence \(a_n\sim\frac12n^2\log n\) by summation, for instance by Stolz–Cesàro. Since \(a_{n+1}/a_n\to1\), for \(Da_n\le x<Da_{n+1}\) we have \(x\sim(D/2)n^2\log n\), \(\log x\sim2\log n\), and \(B_D(x)=n+1\). These identities give the claimed limit. The distinct pairs \(Da_4,Da_5\) and \(Da_1,Da_3\) have the same gap, because \(g_5=10=g_2+g_3\). The differences \(D-1\) and \(4D\) occur, and their greatest common divisor is one for even \(D\).

**Weighted differences.** Let \(r_B(d)\) count pairs at distance exactly \(d\). If \(w_d\ge w_{d+1}\ge0\) and \(w_{M+1}=0\), then
\[
\sum_{d=1}^M w_d r_B(d)
=\sum_{h=1}^M(w_h-w_{h+1})P_B(h)
\le (8/D)\sum_{d=1}^M w_d.
\]
The cumulative bound also controls the number of same-block pairs in any disjoint collection of intervals of diameter at most \(H\). Every such pair is counted once by \(P_B(H)\).

**Fixed-modulus refinements.** Fix \(Q\ge1\) and choose even \(D\ge8Q\). For every \(q\le Q\), every residue \(r\bmod q\), and every integer \(H\ge1\), the number of pairs in \(B_D\) with positive difference at most \(H\) congruent to \(r\bmod q\) is at most \(P_{B_D}(H)\le H/Q\). The integer count is therefore at most \(\lfloor H/q\rfloor\), which is at most the number of integers in \([1,H]\) in that residue class. Thus all cumulative Sidon tests split by residue modulo any fixed finite list still hold for the same example.

The example rules out a deduction using just these cumulative bounds together with inequalities that hold for arbitrary sets. A proof may still exploit the pointwise bounds \(r_A(d)\le1\), the distribution of individual differences over subintervals away from zero, or arithmetic relations among the gaps. This is a partial result. The universal Sidon liminf remains open in this analysis.
