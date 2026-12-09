# The dense square spacing law and a Poisson representation of its first-pole profile

This note gives an explicit all-square positive residual law, a tagged marginal, and an analytic representation of the known square first-pole scaling limit on the whole half-plane on the physical side of the pole. The limiting function is nonzero in a horizontal strip stated below. These results concern square boards, without a long-side assumption.

## A positive spacing law with no singular first gap

For a literal square \(k\times k\) board, let \(C_k\) be its minimum perfect matching cost. Set \(H_1=0\), and independently for \(i=1,\ldots,k-1\) take
\[
       H_{i+1}-H_i\sim \mathrm{Exp}\big(i(k-i)/k\big).
\]
For \(r=1,\ldots,k\), define \(s_r(x)=\#\{j:H_j>H_r+x\}\). Conditional on \(H\), take independent \(T_r\ge0\) with
\[
 \Pr(T_r>x\mid H)=\frac{s_r(x)}k
     \exp\!\left[-x+\int_0^x s_r(v)/k\,dv\right]\quad(x\ge0).
\]
Then \(kC_k\) has the law of \(G+\sum_{r=1}^k T_r\), where \(G\) is an independent unit-rate Gamma of shape \(k\). In particular the explicit saturated spacing law survives on the square itself. Its nonsquare construction's common first gap would have a singular tilted rate at \(m=k\). The residual only uses differences of heights and the displayed square construction needs no such gap.

A direct proof uses [the decreasing-rewards square residual](square-shape-residual.md). In its square matching case the cost speed is \(h_i=k/i\) while the original finite stage lasts an independent \(\mathrm{Exp}(k-i)\) time. Its transformed cost duration in that stage is \(h_i\) times this, giving precisely the displayed \(H\)-gaps. If a particle is in stage \(i\) at transformed time \(H_r+x\), the map back to the original time accumulates \(\int_0^x i(v)/k\,dv\), with \(i(v)=k-s_r(v)\). The conditional survival in the cited construction is \((1-1/h_i)\) times the exponential of minus this original time, exactly the formula above. The last stage has \(s=0\) and survival zero. Thus this argument also identifies the explicit square law within the previously known general square shape decomposition.

The \(H\) process is the infection order in the complete graph susceptible/infected process on \(k\) vertices, each infected vertex infecting each susceptible at rate \(1/k\). One starts infected; assign an independent uniform ordering for the remaining labels. For \(T_r\), choose a uniform target among all \(k\) vertices. From infection rank \(r\), also give a new auxiliary susceptible an independent infection hazard \(i/k\) while \(i\) original vertices are infected. Set \(T_r\) to the smaller of their two infection waiting times, or to zero if the uniform target was already infected. Conditional on the infection times its survival is exactly the preceding product; the target and auxiliary clocks for different \(r\)'s are independent under this conditioning.

This yields an explicit marginal law. \(\Pr(T_r>0)=(k-r)/k\). Given \(T_r>0\), its waiting time until success is the waiting time to the first of two distinguished infections in a complete-graph epidemic with \(k+1\) vertices, starting with \(r\) infected, edge rate \(1/k\). Up to that stopping time the auxiliary vertex is susceptible and cannot infect any original, so the construction agrees path by path. The waiting time is a sum of independent exponential spacings with successive rates \(i(k+1-i)/k\), from \(i=r\) up to just before the first distinguished infection. The stopping position is the earlier of two uniformly sampled distinct ranks among the \(k+1-r\) susceptible positions, independently of the spacings. This is a statement about one tagged residual at a time; the joint residuals share the original epidemic.

## The first-pole profile on \(\Re t>0\)

Let \(t=k^2(1-u)\), \(u=z/k\), and use the pole-normalized square transform of [the square queue](SQUARE_FIRST_ZERO.md):
\[
 F_k(ku)=\frac{(k-1)!}{k^{\,k-1}}(1-u)^{-(2k-1)}S_k(t),\qquad
 S_k(t)=\sum_{d=0}^{k-1}p^{(k)}_{1,d}(t).
\]
The change of scale and sign from [the earlier local limiting series](SQUARE_LIMITING_ZERO.md) is explicit here. Its finite row in the reversed stage \(s=k-i\) is
\[
 [sd\,k/(k-s)+(1-d/(k-s))t]p^{(k)}_{s,d}
   =t[p^{(k)}_{s+1,d}+(k-s-d+1)p^{(k)}_{s,d-1}/k],
\]
for \(1\le d\le k-s\); \(p^{(k)}_{s,0}=1\), with zero exterior.

Let \(N(x)\) be a unit-rate Poisson counting process. For \(s\ge1\) and \(\Re t>0\), put
\[
 B_s(t)=\int_0^\infty \exp\!\left[-\frac1t\int_0^x(s+N(y))\,dy\right]dx .
\]
The following convergence holds locally uniformly on the entire right half-plane:
\[
                         S_k(t)\ \longrightarrow\ S(t)=\mathbb E e^{B_1(t)}.   \tag{1}
\]
In particular any zero of this explicit analytic function in that half-plane would yield physical zeros in the conjectured unit disk for all sufficiently large square ranks.

Here are details. On a compact subset write \(R=\sup 1/\Re(1/t)<\infty\). The limiting random integral is bounded by \(R/s\) in modulus, and is holomorphic in \(t\) by local domination. Write \(P_s(y,t)=\mathbb E\exp(yB_s(t))\). Conditioning on an initial interval of length \(h\), the accumulated part of \(B_s\) is \(h+O(h^2(1+N(h)))\); the multiplicative discount on the remaining independent Poisson process is \(1-sh/t+O(h^2+h\,N(h))\), with expected remainder \(O(h^2)\) locally in \(t\). The chance of one jump is \(h+O(h^2)\) and that of two or more is \(O(h^2)\). Expanding through first order, with the bounded future integral justifying expectation, gives
\[
          s y\,\partial_y P_s=t[(y-1)P_s+P_{s+1}].
\]
Thus \(p_{s,d}=[y^d]P_s\) satisfies \((sd+t)p_{s,d}=t(p_{s+1,d}+p_{s,d-1})\), with \(p_{s,0}=1\) and factorial bounds \((R/s)^d/d!\).

For finite \(k\), division of the row by \(t\) bounds the coefficient of either predecessor by \(R/(sd)\) on the same compact set. Define \(M_s=\prod_{h\ge s}\max(1,2R/h)\), a finite product. Backward induction in \(s\), increasing \(d\), gives
\[
           |p_{s,d}^{(k)}|\le M_s(2R/s)^d/d!.
\]
The ratio from the \(d-1\) predecessor costs at most \(1/2\); that from the \(s+1\) predecessor is at most \((R/(sd))(M_{s+1}/M_s)\le1/2\). Finite exceptional exterior entries are zero. For any fixed \(t\), diagonal extraction therefore gives subsequential limits solving the same infinite recursion. The bounded solution is unique: induct on \(d\) and iterate the difference between two solutions to larger \(s\), where the product of \(|t/(t+sd)|\) tends to zero. Thus each coordinate converges to the Poisson moment. Local boundedness and holomorphy imply local uniform convergence, and the common factorial majorant permits summation over \(d\). This proves (1). A zero of its nonconstant limit would transfer by Rouché on a small right-half-plane circle; \(|1-t/k^2|<1\) throughout that circle and its interior for large \(k\).

There is a direct region of limiting nonvanishing. With \(C_s(x)=\int_0^x(s+N(y))dy\), the variable \(a=C_s(x)\) writes \(B_s=\int_0^\infty e^{-a/t}f_s(a)\,da\), where \(f_s\) is nonnegative, nonincreasing, and bounded by \(1/s\). If \(1/t=A+iB\) with \(A>0\) and \(B>0\), \(-\Im B_1=\int_0^\infty e^{-Aa} f_1(a)\sin(Ba)\,da\) is nonnegative by pairing successive half-periods. The alternating bound by its first half-period gives
\[
 0\le-\Im B_1\le \int_0^{\pi/B}e^{-Aa}\sin(Ba)\,da
 = |\Im t|\,[1+\exp(-\pi\Re t/|\Im t|)] .
\]
Conjugation handles \(B<0\), and real positive \(t\) gives a positive value directly. In particular \(S(t)\ne0\) when \(\Re t>0\) and the right side is strictly less than \(\pi\): the arguments of all \(e^{B_1}\) lie in a common interval of length less than \(\pi\). This includes \(|\Im t|\le\pi/2\) with \(\Re t>0\). The finite square transforms inherit nonvanishing on every fixed compact subset of this region for sufficiently large ranks. This does not exclude zeros of the limiting function elsewhere in the half-plane or physical zeros at other scales.
