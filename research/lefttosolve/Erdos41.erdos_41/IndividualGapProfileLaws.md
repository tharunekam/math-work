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

## A full logarithmic integral for individual profiles

In fact, writing \(\ell_\nu(t)=\log^+(c_0/X(t))\), one has
\[
 \mathbb E_\Pi\!\left[{\bf1}_{\{G=1\}}\int_1^\infty
       \ell_\nu(t)\frac{dt}{t^2}\right]\le 129\log 2. \tag{2}
\]
The integrand is taken as zero for \(G=0\). Thus the full integral,
with no correction in its denominator, is finite for almost every
individual good profile. The proof also gives a uniform finite-interval
version below. Equation (2) strengthens the corresponding conclusion for
one averaged measure in [RankAveragedGapTails.md](RankAveragedGapTails.md).

For \(j\ge1\) and any finite nonempty grid \(T\subset[1,\infty)\) define
\[
 Y_{j,T}(G,\nu)=
  \max_{t\in T}\frac1t{\bf1}_{\{G=1,\ X(t)<c_02^{-j}\}}.
\]
For each fixed \(j,T\), this bounded function is lower semicontinuous:
mass of a closed tail is upper semicontinuous, the good flag is discrete,
and a finite maximum preserves lower semicontinuity.

Take a finite collection of indices \(j\). In the finite inequality of
[ExponentialGapMoments.md](ExponentialGapMoments.md), use \(H=2^{3s}\)
and \(m_j=2^{s+3+j}\). For sufficiently large \(s\), every index in the
collection and every threshold in \(T\) meets the admissibility conditions.
If the block is good and \(\mu_{s+3+j}([t,\infty])<c_02^{-j}\), its
length above \(t m_j^2\) is at most \(m_j^2H^{1/3}/A\).
For each starting point \(s\) and each \(j\), choose a threshold attaining
the finite maximum **for that particular observed block**. The finite
signed-cell estimate applies to all those choices simultaneously:
\[
 \sum_j Y_{j,T}(G_{s+3+j},\mu_{s+3+j})\le128. \tag{3}
\]
This order of choices places the maximum *inside* the eventual expectation.

Average in \(s\) over the intervals producing \(\Pi\). Translation by
\(3+j\) changes the mean of a bounded observable by at most
\(2(3+j)/|I|\). Portmanteau for the bounded lower semicontinuous
observables gives
\(\sum_j\mathbb E_\Pi Y_{j,T}\le128\).
Choosing nested finite grids exhausting the rationals \(t\ge1\)
and letting the index set increase gives by monotone convergence
\[
 \sum_{j\ge1}\mathbb E_\Pi\!\left[
  {\bf1}_{\{G=1\}}\sup_{\substack{t\ge1\ {\rm rational}\\ X(t)<c_02^{-j}}}
                  \frac1t\right]\le128 , \tag{4}
\]
where the empty supremum is zero. For each fixed profile the strict
sublevel set in \(t\) is a ray up to its endpoint. Consequently its
\(dt/t^2\)-integral equals the displayed rational supremum. With
\(N_\nu(t)=\#\{j\ge1:X(t)<c_02^{-j}\}\), Tonelli gives
\(\mathbb E[{\bf1}_{\{G=1\}}\int_1^\infty N_\nu(t)\,dt/t^2]\le128\).
The eligible indices are an initial segment, and
\(\ell_\nu(t)\le(N_\nu(t)+1)\log2\). This proves (2).
Every \(Q\) consecutive blocks contain a good one, which proves the
stated positive lower probability of \(G=1\).

Since \(\ell_\nu\) is nondecreasing, finiteness of its integral implies
that it is finite at all \(t\) and
\[
 \frac{\ell_\nu(t)}t\le\int_t^\infty\ell_\nu(s)\frac{ds}{s^2}\longrightarrow0.
\]
This proves (1). For each fixed law, also
\(\mathbb E[{\bf1}_{\{G=1\}}\ell_\nu(t)]/t\to0\), by (2) and dominated
convergence on the integral tails. Thus even the geometric mean across
good profiles of \(\min(1,X(t)/c_0)\) decays only subexponentially.

For each profile satisfying (2) pointwise, every nonincreasing nonnegative
envelope \(E(t)\) with
\(\int_1^\infty\log^+(c_0/E(t))\,dt/t^2=\infty\) must be exceeded at
arbitrarily large \(t\). If it were an eventual upper bound for \(X\), the
integral of \(\ell_\nu\) would diverge. This is simultaneous for all such
envelopes for that profile, including any fixed multiple of
\(\exp[-t/\log(2+t)]\) and iterated-log variants with divergent integral.

## A finite-interval version with no topology or probability

For \(j\le J\) and \(1\le t\le M\) choose \(s\) sufficiently large for
all these blocks and thresholds to be admissible. Explicitly the rank and
threshold requirements follow from
\(s\ge4J+20\) and \(s\ge2J+8+\lceil\log_2 M\rceil\), together with the
initial lower-size requirement of the finite cell estimate. Let
\(I=[a,b]\) be an integer interval of rank exponents for which
\(a-3-J\) already satisfies these lower bounds. Sum (3) over
\(s\in[a-3-J,b-4]\). For each \(1\le j\le J\), the translated terms
include all \(r\in I\). Nonnegativity gives
\[
 \sum_{r\in I}\sum_{j=1}^J Y_{j,T}(G_r,\mu_r)
       \le128(|I|+J-1) \tag{5}
\]
for all finite rational grids \(T\subset[1,M]\). In particular, writing
\(N_r(t)=\#\{j\ge1:\mu_r([t,\infty])<c_02^{-j}\}\), exhaustion of
the grids and integration over \(dt/t^2\) give
\[
 \sum_{r\in I} G_r\int_1^M\min(J,N_r(t))\frac{dt}{t^2}
       \le128(|I|+J-1).
\]
An endpoint at an irrational \(M\) does not affect the integral. The
cutoffs here matter because every single finite block has finite support.
The almost-sure conclusions concern limits of interval laws, and permit
exceptional subsequences of good blocks with vanishing interval frequency.
