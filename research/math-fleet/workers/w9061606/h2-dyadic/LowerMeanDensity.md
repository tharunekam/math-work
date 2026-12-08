# A missing exponent band forces arbitrarily small lower-endpoint means

Let \(b\) obey the consistency law of the remaining H2, and keep the notation \(F(x)\) for its count of marks up to \(x\) and \(S(N)\) for the square-root mean numerator. If \(\liminf S(N)/N>0\), then for every \(1<\alpha<\beta<2\) a positive lower fraction of natural numbers \(d\) obey \(d^\alpha<b(d)<d^\beta\). This implication holds regardless of the limsup of the mean. Thus any missing-in-density exponent band forces the first H2 alternative, for every \(m,U\).

## Critical lower bound from W96

Fix \(\lambda>0\) with \(S(N)\ge\lambda N\) eventually. The W96 finite Sidon estimate `mark_weight_square` gives, with \(N=4^k\),

\[
 W_k^2=\left(\sum_{x\in E,\,x\le N}\lfloor\sqrt{N/x}\rfloor\right)^2
 \le 1042(k+1)4^k.
\]

Indeed, apply its original \(x+1\) denominator version to the set of marks translated down by one. This finite set is Sidon: equal nonzero differences read out the same lower mark from \(b\). The upper rectangle inequality gives \(S(4^k)\le F(4^{k+1})W_k\), hence

\[
  F(4^j)\ge A\,2^j/\sqrt j,\qquad A=\lambda/(2\sqrt{1042}),
\]
at every sufficiently large \(j\). The companion estimate \(D_k\le2W_k\) from the dyadic weight comparison yields the universal bound \(H_k^2\le4168(k+1)\). Thus the formally valid supercritical cumulative criterion has no instances among consistent codes. The critical lower bound together with the existing lower rectangle estimate also gives the equivalence of a positive normalized lower mean with a positive lower critical count. The latter direction follows directly since \(F(4^j)\gg2^j/\sqrt j\) implies \(H_j\gg\sqrt j\), then \((F(4^j)-1)H_j/2^j\gg1\). Monotonicity of \(S\) transfers this estimate between adjacent dyadic scales.

## Counting gaps with remote lower endpoints

For an arbitrary large integer \(G\), choose integer indices
\[
 r=\lceil\alpha\log_4 G\rceil,\quad t=\lfloor\beta\log_4 G\rfloor.
\]
For \(r<j\le t\) let \(m_j\) count the marks in \((4^{j-1},4^j]\) and \(u_j=m_j/2^j\). Partition each annulus by the ordinary integer bins of length \(G\). It meets at most \(4^j/G+2\le2\cdot4^j/G\) bins once \(G\) is sufficiently large. If \(D_j\) consists of the labels \(1\le d\le G\) whose lower mark lies in that annulus, the finite block inequality gives
\[
 u_j^2\le (2/G)(m_j+2|D_j|).
\]
Different annuli have disjoint \(D_j\). Their total mark population is at most \(F(G^\beta)\le2\sqrt{\lceil G^\beta\rceil}+2=o(G)\) by the Sidon interval capacity. It follows that
\[
 G^{-1}\#\{1\le d\le G:G^\alpha<b(d)\le G^\beta\}
 \ge \tfrac14\sum_{j=r+1}^t u_j^2-o(1).
\]

Center the counts at \(4^r\) by putting \(v_j=(F(4^j)-F(4^r))/2^j\). Then \(v_r=0\) and \(v_j=v_{j-1}/2+u_j\). The identity \(2v_j^2\le v_{j-1}^2+4u_j^2\) follows by expanding \((v_{j-1}-2u_j)^2\ge0\). Summation gives \(\sum_{r<j\le t}v_j^2\le4\sum_{r<j\le t}u_j^2\).

Fix \(\alpha'>\alpha\) with \(\alpha'<\beta\). On \(j\ge \alpha'\log_4 G\), the old count contributes \(F(4^r)/2^j\le2^{1+r-j}=o(1/\sqrt j)\) uniformly, again by interval capacity. Therefore \(v_j\ge A/(2\sqrt j)\) on this range. The harmonic sum from \(\lceil\alpha'\log_4G\rceil\) to \(t\) tends to \(\log(\beta/\alpha')\). Combining the inequalities and letting \(\alpha'\downarrow\alpha\) yields

\[
 \liminf_{G\to\infty}G^{-1}\#\{1\le d\le G:G^\alpha<b(d)\le G^\beta\}
 \ge \frac{\lambda^2}{266752}\log(\beta/\alpha).
\]

For the version with label powers, take an inner interval \((\alpha_0,\beta_0)\) and discard \(d<\epsilon G\). Uniformly on the remaining labels, \(\log d/\log G\to1\); consequently \(d^\alpha<b(d)<d^\beta\). Let \(\epsilon\downarrow0\), then enlarge the inner interval. The same explicit coefficient follows. It makes no claim of sharpness. This excludes any missing-in-density band but leaves the general H2 open.

## Verified statements

The original W96 weight estimate, recompiled from the exact source, supplies the energy bound in `CodeEnergy`. `GapCells.family_energy` and `AnnularLabels.window` verify the finite block and history estimates together, and `FiniteDensity.from_means` turns them into an integer bound for the actual gap labels. `MissingBand.positive_density` gives a uniform explicit fraction of occupied labels at geometric cutoffs. `IntrinsicBand.positive_density` transfers the estimate to genuine powers of each gap on **every** integer cutoff, including rational intervals with endpoints 1 and 2. Its `dichotomy` theorem gives the exact original H2 conclusion whenever one such rational interval has zero lower natural density. The explicit logarithmic coefficient above uses the separate harmonic-limit argument; the Lean theorem proves positive lower density with a different explicit intermediate bound.

`CriticalReduction.equivalent` checks the equivalence between the exact signed H2 declaration and the restriction to codes with positive lower density in every rational power interval. The unrestricted theorem remains open. Independently, `Subquadratic.eventual_small_mean` proves the small-mean conclusion by a finite spacing argument when the code is eventually bounded by one fixed power strictly below two.
