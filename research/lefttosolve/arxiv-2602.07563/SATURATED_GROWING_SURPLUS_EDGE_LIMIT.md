# The growing-surplus edge on exactly singly saturated rectangles

Take $n=k$, $m=k+g$, $g\to\infty$ and $g=o(k)$. Let $w_0=g/m$, $A=k(1-u)$, $w=w_0-A/k$, $a=A/w$, and $R_k=F/[H_0(v/w)^k]$ as in the [asymmetric growing-surplus theorem](ASYMMETRIC_GROWING_SURPLUS_EDGE_LIMIT.md), with $v=1-A/k$. Then
\[
                    (k/g)^a R_k(a)\ \longrightarrow\ \exp(-\gamma_E a)       \tag{1}
\]
locally uniformly on $\Re a>-1/16$, with all fixed derivatives. Here $\gamma_E$ is Euler's constant. Thus for every fixed $M<\infty$, the entire physical cap $|1-u|\le M g/k^2$, $|u|<1$, is eventually zero-free. The new content is complex compactness for arbitrary bounded imaginary parts in this half-plane. The positive-axis limit already follows from the asymmetric theorem at $\beta=0$.

## Integrating all U labels that do not remove an active V

Write $K=g$. In V-rate-one time the U rate at $e$ extinct labels is exactly $(a/k)(k-e)$, with uniform selection. Thus the remaining labels carry independent U clocks of rate $a/k$ at real positive $a$. The V clocks have rate one, the penalty is $\exp[-\kappa\int e(t)d(t)dt]$ with $\kappa=(1+a/k)/K$, and each doubly live removal pays $p=w/v=O_D(K/k)$ on a fixed compact set $D\subset\{\Re a>-1/16\}$. In particular $\Re\kappa\ge1/(2K)$ eventually, $s=|\kappa|/\Re\kappa\le1+C_D/k^2$. Fix $\delta=1/16$ throughout the estimates. They will give
\[
       |R_{1,d}|\le C_D(1+d/K)e^{-c d/K},\qquad
       |R_{1,d}-1|\le C_D d/K                                            \tag{2}
\]
for $0\le d\le k-1$.

Condition on the $d$ independent V lifetimes $V_i$ in the state reached after the first U removal. Expand by the set $H$ of initially double labels whose U clock rings before their own V lifetime, and fix their hit times $t_i\in[0,V_i]$. Then the future double count $D_H(t)$ is deterministic: labels in $H$ last through $t_i$ and the others through $V_i$. Put $B_H(t)=\int_t^\infty D_H(r)dr$. A U expiry at $S$ contributes the donor penalty $\exp[-\kappa B_H(S)]$ because it increases $e$ by one. There is also the baseline penalty $\exp[-\kappa\int D_H]$ from $e=1$ initially.

All other U clocks can be integrated independently. For a nondouble label start its clock at $x=0$. For an unhit double label pay the survival $e^{-a V_i/k}$ and start the remaining clock at $x=V_i$. For either case integration by parts yields the normalized donor factor
\[
 \phi(x)=e^{-\kappa B_H(x)}+\int_x^\infty \kappa D_H(t)e^{-\kappa B_H(t)}
                                                e^{-(a/k)(t-x)}dt .        \tag{3}
\]
This follows from $\partial_t e^{-\kappa B_H(t)}=\kappa D_H(t)e^{-\kappa B_H(t)}$ and the U holding survival. A hit label instead contributes $p(a/k)e^{-(a/k)t_i}dt_i$ and its donor penalty. The finite formula extends analytically by these expressions. Equivalently each U integral includes only clocks through the final V time, with its unfinished survival. The estimates below give integrable compact majorants for each finite rank; the resulting analytic identity agrees with the physical rational recursion on the positive axis.

For fixed lifetimes, use a nonnegative auxiliary variable $Z$ with tail
\[
 \Pr(Z>t)=1-\exp[-(\Re\kappa)B^0(t)],\qquad B^0(t)=\sum_i(V_i-t)_+ .
\]
It may have an atom at zero and has finite support for fixed $V$. With $\kappa$ replaced by its real part, the atom and density in (3), before the last exponential, are a probability measure. Its excess time above $x$ has tail $1-e^{-(\Re\kappa) B_H(x+t)}\le\Pr(Z>t)$. The complex measure with the original $\kappa$ has total mass one and is dominated in absolute value by $s$ times this real measure. Therefore
\[
 |\phi(x)|\le s\,\mathbb E e^{\delta Z/k},\qquad
 |\phi(x)-1|\le C_D k^{-1}\mathbb E[Z e^{\delta Z/k}].
\]
In a product over at most $k$ such sites, $s^k\le C_D$. Positive correlation of nondecreasing functions of the same real random variable gives $(\mathbb E e^{\delta Z/k})^k\le\mathbb E e^{\delta Z}$. Telescoping the product around one and applying the same correlation inequality gives
\[
 \left|\prod\phi(x)\right|\le C_D\mathbb E e^{\delta Z},\qquad
 \left|\prod\phi(x)-1\right|\le C_D\mathbb E[Z e^{\delta Z}].           \tag{4}
\]
These comparisons use a single auxiliary variable for the product majorant. Charging a maximum-volume likelihood to every independent complex U clock would lose the desired uniformity.

From $\Pr(Z>t)\le (C_D/K)\sum_i(V_i-t)_+$ and integration of the respective increasing test derivatives,
\[
 \mathbb E e^{\delta Z}\le 1+(C_D/K)\sum_i e^{\delta V_i},\qquad
 \mathbb E[Z e^{\delta Z}]\le (C_D/K)\sum_i e^{2\delta V_i}.              \tag{5}
\]
For example $\int_0^V e^{\delta t}(V-t)dt\le e^{\delta V}/\delta^2$, and the factor $1+\delta t$ for the second test is absorbed in the doubled exponent.

## Summing hits and retaining damping

For a fixed hit subset $H$, bound each donor penalty at a known hit by one. The baseline penalty from each unhit label and its U survival cost at most $e^{-V_i/(3K)}$, since $\Re\kappa-\delta/k\ge1/(3K)$ eventually. For hit labels the absolute hit-time mass costs at most $b_h V_i e^{\delta V_i/k}$ with $b_h=C_D|p|/k$. Using (4)–(5), the absolute contribution is at most a constant times
\[
 \mathbb E\left[\left(1+\frac{C_D}{K}\sum_i e^{\delta V_i}\right)
     \prod_{i\in H} b_h V_i e^{\delta V_i/k}\prod_{i\notin H} e^{-V_i/(3K)}\right].
\]
Each $V_i$ is an independent unit exponential. For either displayed site weight its expectation with the extra $e^{\delta V_i}$ divided by its original expectation is bounded by an absolute constant. Thus summing all $H$ gives at most $C_D(1+d/K)(u_0+C b_h)^d$, $u_0=(1+1/(3K))^{-1}$. Since $Kb_h=O_D(K^2/k^2)=o(1)$ this proves the first part of (2). The sum of nonempty hit terms is at most $C_D(1+d/K)d b_h (u_0+C b_h)^{d-1}\le C_D d/K$, by binomial differentiation and exponential decay. At $H=\varnothing$ the other two factors combine into $\exp[-(\kappa+a/k)\sum_i V_i]$ of modulus at most one. Its distance from one is at most $C_D\sum_i V_i/K$. The product of the $\phi$ differs from one by (4)–(5), at expected cost $O_D(d/K)$. These estimates also cover $d=0$ directly. This proves the second part of (2).

The exact first-U threshold decomposition with $j=\lfloor K\rfloor$, and (2) for its continuations, now bound $(k/K)^aR_k$ locally uniformly in the full stated half-plane: the difference term below the threshold integrates $j e^{-t}$ against $|a|e^{-(\Re a)t}/K$, and the above-threshold beta sum is absolutely convergent with its exponential tail in $d/K$. The proof is the final normal-family step of the asymmetric theorem. Its real $\beta=0$ limit is $e^{-\gamma_E a}$. The identity theorem gives (1), and the image in the $a$ coordinate of each physical cap in the statement lies in a common compact subset, proving nonvanishing there.
