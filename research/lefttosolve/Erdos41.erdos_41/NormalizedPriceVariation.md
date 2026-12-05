# The positive increments of the normalized cubic price

Let \(0=a_1<a_2<\cdots\) be an infinite integer \(B_3\) row with
\(a_i\le D i^3\), \(D>0\). Write \(b_i=a_i/i^3\) for its actual price
at rank \(i\), \(\Delta b_i=b_{i+1}-b_i\), and \(v_i=i\Delta b_i\).
There is a quantitative obstruction even after subtracting the increments
of an arbitrary function with bounded slope in logarithmic rank.

For each fixed \(L\ge0\), every sufficiently long interval of dyadic ranks
has positive variation of \(b_i\) in excess of \(L/i\). More precisely, put
\(A_0=128\max(1,D)^{1/3}\),
\(Q=1+\lceil\log_4(18\max(1,D))\rceil\),
\(c=1/(16A_0Q)\), \(B=(256Q+1)\log 2\), and \(H=112D+64\). Then
\[
 \liminf_{K\to\infty}\ \inf_{a\ge1}
 \frac1K\sum_{2^a\le i<2^{a+K}}(\Delta b_i-L/i)_+
 \ \ge\ \frac{c}{64}\exp[-HB(\max(1,2L)+1)].
 \tag{1}
\]
If \(y_{i+1}-y_i\le L/i\), the same lower bound holds for the positive
variation of \(b-y\). In particular a bounded-slope correction in
logarithmic rank always leaves variation proportional to the length of the
rank interval measured on the logarithmic scale. When \(L=0\), boundedness of
\(b\) gives the same lower bound for its negative variation. The
positive variation per octave is at most \(8D\), since
\((\Delta b_i)_+\le(a_{i+1}-a_i)/(i+1)^3\). These elementary bounds make the
linear order in the number of octaves exact.

## A tail integral for the logarithmic slope

Compactify \([0,\infty)\) by its single point at infinity. For \(m=2^r\) use the
finite measure
\[
 \sigma_r=\sum_{m\le i<2m}(\Delta b_i)_+\,\delta_{(v_i)_+}.
\]
For every interval-average weak limit
\(\sigma=\lim |I|^{-1}\sum_{r\in I}\sigma_r\), over arbitrary consecutive
integer intervals with lengths tending to infinity, one has
\[
 \int_1^\infty \log^+\!\left(\frac{c}{32\sigma([t,\infty])}\right)
                   \frac{dt}{t^2}\ \le HB. \tag{2}
\]
The closed tail includes any weight at infinity. In particular every such
limit either charges infinity, or has unbounded finite tails obeying
\(\log^+(c/(32\sigma([t,\infty])))=o(t)\). Thus the change from normalized
gaps to the increments of the price itself preserves the logarithmic tail
obstruction.

To prove this, write \(g_i=a_{i+1}-a_i\), and apply the interval-average
theorem in [RankAveragedGapTails.md](RankAveragedGapTails.md) to
\[
 \mu_r={\bf1}_{\{a_{2m}\ge2a_m\}}\frac1{m^3}
       \sum_{m/2\le i<2m} g_i\,\delta_{g_i/m^2}.
\]
The exact increment of the price in the numerator is
\[
 (i+1)^3\Delta b_i
 =g_i-a_i(3/i+3/i^2+1/i^3)\ \ge\ g_i-7D i^2.
\]
For \(m/2\le i<2m\) and \(g_i>56D m^2\), it follows that
\(\Delta b_i\ge g_i/(16m^3)\) and \(v_i\ge g_i/(32m^2)\).
For every \(t\ge1\), put \(u=Ht/2\), which dominates \(56D\) and \(32t\).
Consequently
\[
 \mu_r((u,\infty])\le
 16\big(\sigma_{r-1}([t,\infty])+\sigma_r([t,\infty])\big).
 \tag{3}
\]
Along any intervals producing \(\sigma\), take a further subsequence along
which the averages of \(\mu_r\) converge to \(\nu\). Widths one shift the
averages of \(\sigma_r\) by \(O(D/|I|)\), since each has mass at most \(8D\).
Using that \((u,\infty]\) is open and \([t,\infty]\) closed, (3) and
Portmanteau give
\[
 \nu([Ht,\infty])\le\nu((u,\infty])\le32\sigma([t,\infty]).
\]
The integral bound for \(\nu\), followed by the substitution \(w=Ht\),
now gives (2), including the case of zero tails.

Finally, monotonicity of the logarithm in (2), integrated over \([s,\infty)\),
gives \(\sigma([s,\infty])\ge(c/32)e^{-HBs}\) for \(s\ge1\).
Set \(t=\max(1,2L)\). On \(\{v_i>t\}\) one has
\((\Delta b_i-L/i)_+\ge(\Delta b_i)_+/2\). If (1) failed, choose growing
intervals witnessing the failure and take a subsequential weak limit
\(\sigma\). The open tail \((t,\infty]\) has limiting lower average mass
at least \(\sigma((t,\infty])\ge\sigma([t+1,\infty])\).
This proves (1). The same argument applies to intervals starting far beyond
any prescribed finite threshold. The statements concern necessary behavior
under the open cubic bound and do not settle its existence.
