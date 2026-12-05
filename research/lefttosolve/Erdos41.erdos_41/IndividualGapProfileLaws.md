# Individual gap profiles in a cubically bounded infinite B₃ row

Let \(0=a_1<a_2<\cdots\) be an integer \(B_3\) row with \(a_i\le D i^3\).
For \(m=2^r\) call the block good if \(a_{2m}\ge2a_m\).
Let \(G_r\) be its indicator, \(g_i=a_{i+1}-a_i\), and
\[
 \mu_r=G_r m^{-3}\sum_{m/2\le i<2m}g_i\,\delta_{g_i/m^2}.
\]
Take any intervals \(I\) of consecutive dyadic-rank exponents whose
lengths tend to infinity. Use the weak topology on finite measures
on the compact space \([0,\infty]\). Each \(\mu_r\) has mass at most
\(8D\). The empirical laws \(|I|^{-1}\sum_{r\in I}\delta_{(G_r,\mu_r)}\)
therefore have subsequential limits \(\Pi\). These are probability laws on
a good-block indicator and an entire normalized gap measure. Write
\((G,\nu)\sim\Pi\) and \(X(t)=\nu([t,\infty])\).
Set \(A=128\max(1,D)^{1/3}\), \(c_0=1/(8A)\), and \(Q=1+\lceil
\log_4(18\max(1,D))\rceil\).

For every such law, \(\Pi(G=1)\ge1/Q\), and for \(\Pi\)-almost every
profile with \(G=1\),
\[
 X(t)>0\quad(t\ge1),\qquad
 \log^+(c_0/X(t))=o(t). \tag{1}
\]
This controls individual good-block profiles. An individual profile can
have an atom at infinity, representing gap length that escapes in the
ordinary uncompactified normalization. If it has no such atom, (1)
requires unbounded finite support and gives an infinite exponential moment
for every positive exponential rate.

## A simultaneous estimate for quantiles across profiles

For \(j\ge1\), define
\[
 \eta_j=\sup_{t\ge1}\frac{\Pi(G=1,\ X(t)<c_0 2^{-j})}{t}.
\]
The sequence is nonincreasing and satisfies
\[
 \sum_{j\ge1}\eta_j\le128. \tag{2}
\]
To see this, take finitely many indices \(j\) and independently select
thresholds \(t_j\ge1\). Apply the finite cell inequality from
[ExponentialGapMoments.md](ExponentialGapMoments.md) at \(H=2^{3s}\)
and block \(m_j=2^{s+3+j}\). For all sufficiently large \(s\), every
chosen index and threshold meets its admissibility conditions. If the
block is good and \(\mu_{s+3+j}([t_j,\infty])<c_02^{-j}\), its length
above \(t_jm_j^2\) is at most \(m_j^2H^{1/3}/A\). Thus
\[
 \sum_j\frac1{t_j}
 {\bf1}_{\{G_{s+3+j}=1,\ \mu_{s+3+j}([t_j,\infty])<c_02^{-j}\}}
 \le128 .
\]
Average in \(s\) over the intervals producing \(\Pi\). For fixed \(j\),
translation by \(3+j\) changes the mean by at most \(2(3+j)/|I|\).
The event in the indicator is open in the profile space: mass of a
closed tail is upper semicontinuous, and the good flag is discrete.
Portmanteau gives a limiting lower probability at least its probability
under \(\Pi\). Taking the finite independent suprema yields (2).
The lower frequency of good blocks follows because every \(Q\) consecutive
blocks contain one good block.

For any integer \(B\ge1\), Cauchy condensation of (2) gives
\[
 \sum_{k\ge0}\Pi\!\left(G=1,\ 
       X(B2^k)<c_0\,2^{-2^k}\right)
 \le B\sum_{k\ge0}2^k\eta_{2^k}<\infty.
\]
Borel–Cantelli requires no independence. Almost surely on \(G=1\), for
every integer \(B\), the lower tail bound holds at \(B2^k\) for every
sufficiently large \(k\). Interpolation by monotonicity gives
\(\limsup_{t\to\infty}t^{-1}\log^+(c_0/X(t))\le2\log(2)/B\).
Let \(B\) tend to infinity to obtain (1).

## An integrable constraint on the law of individual profiles

Put \(\ell(t)=\log^+(c_0/X(t))\). There is an absolute constant \(C\)
such that
\[
 \mathbb E_\Pi\!\left[
 {\bf1}_{\{G=1\}}\int_1^\infty
  \frac{\ell(t)}{\log(2+\ell(t))}\frac{dt}{t^2}\right]\le C. \tag{3}
\]
The random integrand is defined to be zero on the event \(G=0\).
In fact for a fixed \(j\), integration of
\(\Pi(G=1,\ X(t)<c_02^{-j})\le\min(1,t\eta_j)\) over \(dt/t^2\)
gives at most \(\eta_j(1+\log(1/\eta_j))\), interpreted as zero at
\(\eta_j=0\). Dividing by \(\log(j+1)\) makes this summable. When
\(\eta_j\ge(j+1)^{-2}\) it is bounded by a constant times \(\eta_j\).
When \(\eta_j<(j+1)^{-2}\), monotonicity of
\(u(1+\log(1/u))\) on \((0,1]\) instead gives a constant times
\((j+1)^{-2}\).

Write \(N(t)=\#\{j\ge1:X(t)<c_02^{-j}\}\). The eligible indices are
an initial interval and \(\ell(t)\le(N(t)+1)\log2\). The sum
\(\sum_{j\le N(t)}1/\log(j+1)\) bounds \(N(t)/\log(N(t)+1)\) from below
when \(N(t)>0\). Tonelli and the preceding summability prove (3).
The stronger, undivided logarithmic integral for the single *averaged*
measure is established in [RankAveragedGapTails.md](RankAveragedGapTails.md).

## Failure of fixed tail envelopes for almost every good profile

Let \(E(t)\) be any fixed, nonincreasing, nonnegative envelope on
\([1,\infty)\) such that
\[
 \int_1^\infty\log^+(c_0/E(t))\,dt/t^2=\infty.
\]
Then for \(\Pi\)-almost every good profile, \(X(t)>E(t)\) at arbitrarily
large \(t\). This statement holds simultaneously for every member of any
prescribed countable family of envelopes, including any fixed multiples
of \(\exp[-t/\log(2+t)]\) and of its iterated-log variants with divergent
integral.

Indeed, if \(X(t)\le E(t)\) eventually with positive good-profile
probability, some fixed integer \(t_0\) and positive probability
\(\rho\) work for all \(t\ge t_0\). Measurability can be read using the
countable set of fixed test thresholds in the following argument.
Let \(T_j=\inf\{t\ge t_0:E(t)<c_02^{-j}\}\), with infinity allowed.
The layer count of \(\log^+(c_0/E(t))\), integrated over \(dt/t^2\),
gives \(\sum_j1/T_j=\infty\). For any finite \(T_j\) one can choose a
deterministic \(t_j<2T_j\) in that strict level set. Then
\(\eta_j\ge\rho/t_j\); summation contradicts (2). The conclusions apply
to every weak interval law; special subsequences of good blocks with
vanishing interval frequency need not represent a typical profile.
