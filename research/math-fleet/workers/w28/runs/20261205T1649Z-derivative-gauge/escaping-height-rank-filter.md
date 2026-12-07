# A half-rank bound for low-cubic predecessors at escaping height

Fix $x\in(0,1)$ and $\theta>1/2$. Write $H=2^j$, $L=\log H$, $\ell=\log L$, and for a positive successor label $m=np$ with $H<T_m\le2H$, $p=P^+(m)\le2H$, let

$$
r=\frac{\log n}{L},\qquad Z=\sum_{q\mid n}\left(\frac{\log q}{L}\right)^3,\qquad N_n=\omega(n).
$$

There are constants $c_\theta,R_\theta>0$ for which the total child potential $\sum_m U_m$ over all these dyads with

$$
r\ge R_\theta,\qquad Z/r\le c_\theta,\qquad N_n\ge\theta L/\ell
$$

is finite. The bound holds at every interior centre, without assuming differentiability. For every fixed $C>0$ a second family of finite total potential is given by

$$
r\ge R_\theta,\qquad Z\le C\ell,\qquad
R_{\rm eff}:=\sqrt{r^3/Z}\ \ge\ \theta L/\ell.                    \tag{1}
$$

Thus, at a putative finite positive derivative, after removal of these finite-potential children, the remaining low-cubic, sufficiently high predecessors obey $r^3<\theta^2 (L/\ell)^2 Z$. The coefficient $\theta^2$ can be any fixed number greater than $1/4$, with the height threshold depending on this choice.

**Proof.** Draw the ordinary independent prefix through $2H$; each marked prime has probability $1/q$. Write $k$ for its total mark count and $E=\{R_m\in x+[1/2,1]/H\}$. For every fixed $t>0$ the count with or without any specified sites satisfies

$$
\mathbb E[(1+k)1_{k\ge tL/\ell}]\le H^{-t+o(1)}.
$$

Indeed $\lambda=\sum_{q\le2H}1/q=O(\ell)$. For $z=L/\ell^2$, the tilted first moment is at most $(1+z\lambda)e^{(z-1)\lambda}$; multiply by $z^{-tL/\ell}$. On the dyad the exact label probability is $V(2H)/\varphi(m)\asymp_x 1/(mL)$, and $\log m/L\le2k$ for large $H$. It follows that the sum of $U_m$ over any event on this dyad is at most $O_x(H/L)\mathbb E[(1+k)1_{E\cap\mathrm{event}}]$. The contribution of $k>2L/\ell$ is summable over $H=2^j$.

Choose fixed $A>1$ and $0<\delta<1/2$ with $\delta+1/(2A)<\theta-1/2$. On $k\le2L/\ell$, primes of $n$ up to $L^A$ contribute at most $2A$ to $r$. Primes at least $H^\delta$ contribute at most $Z/\delta^2$. Choose $c_\theta=\delta^2/4$ and $R_\theta=4A+4$. The intervening primes then have normalized logarithmic product at least $3r/4-2A>1/2$. Multiply intervening marked primes until their product $w$ first reaches $H^{1/2-\delta}$. It is at most $\sqrt H$ and contains at most $L/(2A\ell)$ marks.

Delete the marks of $w$. The residual prefix still has at least $(\theta-1/(2A))L/\ell$ marks. For a fixed residual configuration its Euler ratio is $R'\le1$. Each permissible insertion must have $R'\ge x/2$, $R_w\ge x/2$ and $R_w\in (x+[1/2,1]/H)/R'$. Its interval length is $O_x(1/H)$. Distinct squarefree $w$ give distinct Euler ratios, whose denominators are at most $\sqrt H$, hence at most $O_x(1)$ are available. Adding the marks multiplies the configuration probability by $1/\varphi(w)\ll_x H^{-1/2+\delta}$. Summing over residual configurations and using the ordinary rank tail gives

$$
\Pr(E,\ k\le2L/\ell,\ \mathrm{first\ family})
\ll_x H^{-1/2+\delta-\theta+1/(2A)+o(1)}.
$$

The exponent is strictly below $-1$. Multiplying by $O_x((H/L)(1+2L/\ell))$ leaves a power saving, which is summable across the dyads. This single deletion sums all final primes at once.

For (1), Hölder gives $r^3\le N_n^2 Z$, so $R_{\rm eff}\le N_n$. On the count truncation with $Z\le C\ell$ one has $r\ll_C L^{2/3}/\ell^{1/3}=o(L/\ell)$. Under (1), $Z/r=(r/R_{\rm eff})^2=o(1)$ uniformly. Thus the second family is eventually a subfamily of the first on the count truncation. Its remaining count tail was already included.

The known large-cubic filter leaves $Z\le M_0+C u^3\log\log H$ with $u\le1+o(1)$ on these child dyads, so its surviving predecessors do satisfy the absolute cubic cap used in (1). The result does not control high-height configurations with substantially smaller effective rank.
