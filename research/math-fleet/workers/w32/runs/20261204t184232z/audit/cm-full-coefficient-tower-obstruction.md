# Full CM norm-element coefficients: a conditional growing-family obstruction

Status: ordinary mathematical deduction, not Lean-verified and not an upstream submission. The fixed-field norm-element formula and exact half-product-disk geometry are supplied by the independently reviewed companion blob 4c42d851ddabca22d55d121e3eb9ea3792044efa. The growing-family deduction below states its generalized Brauer–Siegel hypotheses explicitly. No novelty or solution of the original distinct-distance problem is claimed.

## 1. Coefficient and exact fixed-field interpretation

Let K/F be quadratic CM, with F totally real of degree d. Write t for the number of finite ramified F-primes and kappa_L for the residue of zeta_L at 1. Define
\[
 E_{\rm in}=\prod_{\mathfrak p\ {\rm inert}}(1-N\mathfrak p^{-2})^{-1},
 \qquad
 E_{\rm ram}=\prod_{\mathfrak p\ {\rm ramified}}(1-N\mathfrak p^{-1})^{-1},
\]
\[
 C_{K/F}=2^{1-t}
       \frac{\sqrt{\kappa_K E_{\rm in}E_{\rm ram}}}
            {\sqrt\pi\,\kappa_F},
 \qquad
 \mathcal E_{K/F}=
 \left(\frac2\pi\right)^d
 \sqrt{\frac{|\Delta_K|}{\Delta_F}}\,C_{K/F}.
 \tag{1}
\]
The companion proves, for a fixed field,
\[
 \#\{\alpha=x\bar x\in O_F: x\in O_K,\
            0<\sigma(\alpha)\le T\text{ for all }\sigma\}
 \sim C_{K/F}\frac{T^d}{\sqrt{\Delta_F}\sqrt{\log(T^d)}}.
 \tag{2}
\]
The coefficient concerns actual integral norm elements. It already includes principal-ideal selection, positive-unit shapes, and asymptotic integral realization by split-prime saturation.

For complete half-product disks
\[
 A_R=\{x\in O_K:|\tau_j(x)|\le R\ (\forall j),\
                    \operatorname{Im}\tau_1(x)>0\},\qquad B_R=-A_R,
\]
embedded into the plane by tau_1, put n_R=|A_R|=|B_R|. They are disjoint and
\[
 \lim_{R\to\infty}
 \frac{|\Delta(A_R,B_R)|\sqrt{\log n_R}}{n_R}
 =2\mathcal E_{K/F}.
 \tag{3}
\]
This equality is stronger than an upper count for an enclosing region. A fixed Minkowski-lattice covering radius rho gives
\[
 \mathcal N_{K/F}(4(R-\rho)^2)-O_K(R^{2d-1})
 \le|\Delta(A_R,B_R)|\le\mathcal N_{K/F}(4R^2).
\]
Indeed, a vector w in the smaller product disk with |Im tau_1(w)|>2rho is a cross difference by rounding w/2 to the lattice. Remaining representatives lie in a fixed-thickness slab containing O_K(R^{2d-1}) lattice points. This error is negligible in (2). The companion supplies every detail.

For arbitrary subsets or partitions one only has the upper bound by the norm palette; equality (3) is specific to these complete half-product disks.

## 2. Growing-family assumptions

Consider K_i/F_i with d_i=[F_i:Q] tending to infinity. Assume:

1. The root discriminants of K_i are bounded. Consequently those of F_i are bounded and
   \[
    \log N_{F_i/Q}\mathfrak D_{K_i/F_i}=O(d_i).
    \tag{4}
   \]
2. After passage to a subsequence if necessary, L=lim(log Delta_F_i)/(2d_i) exists, the limit of (log |Delta_K_i|)/(2d_i) also exists, and the joint splitting counts per d_i have limits. Both genus-per-degree limits can be extracted because the root discriminants are bounded. For each rational prime power q, denote these limits by a_q, b_q, c_q for split, inert, and finite ramified F_i-primes of norm q. Put alpha_q=a_q+b_q+c_q.
3. The generalized Brauer–Siegel residue identities hold for both families:
   \[
    \lim_i\frac{\log\kappa_{F_i}}{d_i}
      =\sum_q\alpha_q\,\ell(q),
    \tag{5}
   \]
   \[
    \lim_i\frac{\log\kappa_{K_i}}{d_i}
      =\sum_q(2a_q+c_q)\ell(q)+\sum_q b_q\ell(q^2),
       \qquad \ell(q)=\log\frac q{q-1}.
    \tag{6}
   \]
   The sums are finite or convergent, as guaranteed by the applicable residue theorem and basic inequality.

Hypothesis 3 is not an automatic consequence of the unconditional basic inequality. A primary unconditional sufficient case is that both families are asymptotically good towers of almost normal number fields: Tsfasman–Vladut, Theorem 7.3. In particular, compatible bounded-root-discriminant normal CM towers with their real-subfield towers fit this scope. Bounded root discriminant gives positive archimedean density, hence asymptotic goodness. Their Theorem 7.2 gives a broader statement under GRH; that version must retain GRH.

The restriction to towers and almost normal fields in the cited unconditional theorem is intentional. No unconditional residue formula for arbitrary degree-growing families is used here.

The joint splitting limits can always be extracted from bounded counts along a diagonal subsequence. Once both genus-per-degree limits are fixed, they give the usual asymptotic exactness of both families; inert primes of F_i of norm q become K_i-primes of norm q^2, whereas a split prime becomes two primes of norm q.

Primary source for the residue theorem and basic inequalities:
M. A. Tsfasman and S. G. Vladut, Infinite Global Fields and the Generalized Brauer–Siegel Theorem, arXiv:math/0205129v1.
https://arxiv.org/pdf/math/0205129
Theorem 7.3 is on printed p.44; the unconditional strengthened basic inequality is Proposition 3.1 on printed p.22. Theorem 7.2 is explicitly a GRH theorem.

## 3. Uniform tails for the extra local factors

For every prime power q, the number of primes of F_i of norm q is at most d_i. Therefore
\[
 \frac{\log E_{{\rm in},i}}{d_i}
 \longrightarrow\sum_q b_q\ell(q^2),
 \tag{7}
\]
because the tail is bounded by
\(\sum_{q>B}\ell(q^2)\), which tends to zero even if all integers q>=2 are included.

The discriminant bound (4) gives
\[
 \frac{\#\{\mathfrak p\ {\rm ramified}:N\mathfrak p>B\}}{d_i}
 \le \frac{C}{\log B}.
 \tag{8}
\]
It follows that
\[
 \frac{t_i}{d_i}\longrightarrow\sum_q c_q.
 \tag{9}
\]
Similarly, since t_i/d_i is bounded and ell(q) tends to zero,
\[
 \frac{\log E_{{\rm ram},i}}{d_i}
 \longrightarrow\sum_q c_q\ell(q).
 \tag{10}
\]
The relative discriminant has exponent at least one at each ramified prime. Fatou's inequality, applied first at a fixed finite cutoff, gives
\[
 \liminf_i\frac{\log N\mathfrak D_{K_i/F_i}}{d_i}
 \ge\sum_q c_q\log q.
 \tag{11}
\]
Any discriminant mass escaping to large norm contributes nonnegatively; it is not discarded as a possible negative error.

These arguments justify the displayed infinite sums. They do not replace a growing cutoff with a fixed cutoff without controlling its tail.

## 4. Exact cancellation of residue and Euler factors

For brevity write ell(q)=log(q/(q-1)). Combining (5)--(7) and (10), the degree-normalized limit of
\[
 \frac12\log\kappa_{K_i}-\log\kappa_{F_i}
       +\frac12\log E_{{\rm in},i}
       +\frac12\log E_{{\rm ram},i}
\]
is
\[
 -\sum_q b_q\log(1+1/q).
 \tag{12}
\]
The cancellation is local:

* split primes: a_q ell(q)-a_q ell(q)=0;
* inert primes: b_q[ell(q^2)-ell(q)]=-b_q log(1+1/q);
* ramified primes: (1/2)c_q ell(q)-c_q ell(q)+(1/2)c_q ell(q)=0.

In particular, inert prime ideals of K have norm q^2, not q. This is required for (12).

Using the tower discriminant identity
\[
 |\Delta_{K_i}|=\Delta_{F_i}^2\,N\mathfrak D_{K_i/F_i},
\]
equations (1), (9), (11), and (12) imply
\[
 \liminf_i\frac{\log\mathcal E_{K_i/F_i}}{d_i}
 \ge \log(2/\pi)+L
       -\sum_q b_q\log(1+1/q)
       +\sum_q c_q\bigl(\tfrac12\log q-\log2\bigr).
 \tag{13}
\]
The fixed factors 2 and sqrt(pi) in (1) disappear after division by d_i.

The finite-ramification genus loss is therefore chargeable to the same prime budget as the inert-prime saving. Indeed
\[
 \log2-\tfrac12\log q\le\log(1+1/q)
 \tag{14}
\]
is equivalent to \(2\sqrt q\le q+1\). Only q=2 or3 can even give a negative ramification contribution in (13). Since split, inert, and ramified prime sets are disjoint,
\[
 \liminf_i\frac{\log\mathcal E_{K_i/F_i}}{d_i}
 \ge\log(2/\pi)+L
       -\sum_q\alpha_q\log(1+1/q).
 \tag{15}
\]

## 5. The unconditional basic inequality leaves a positive gap

Tsfasman–Vladut Proposition 3.1, rescaled from genus normalization to degree normalization for the totally real F_i, states
\[
 \sum_q\alpha_q\,W(q)
       +\frac{\gamma}{2}+\frac12+\log(2\sqrt\pi)\le L,
 \qquad
 W(q)=2\log q\sum_{m\ge1}\frac1{q^m+1}.
 \tag{16}
\]
This input is unconditional. It is separate from the residue identities (5)--(6).

For q>=2,
\[
 W(q)\ge\frac{2\log q}{q+1}>\log(1+1/q).
 \tag{17}
\]
One elementary verification uses the decreasing function
\((1+1/x)^{x+1}\):
\[
 (1+1/q)^{q+1}\le(3/2)^3<4\le q^2.
\]
Equations (15)--(17) give the precise conclusion
\[
 \boxed{\displaystyle
 \liminf_i\frac{\log\mathcal E_{K_i/F_i}}{d_i}
 \ge c_*:=\frac{\gamma}{2}+\frac12+\log\frac4{\sqrt\pi}
 =1.602537250645957\ldots>0.}
 \tag{18}
\]
The weaker unconditional basic inequality with weight log(q)/(q-1) also suffices and gives c_*-1/2=1.102537250645957....

Thus the full coefficient, with the renormalized infinite Euler product and the principal/unit/genus factors included, grows exponentially in every family satisfying the stated hypotheses. It cannot tend to zero there.

## 6. Consequence for actual balanced half-product disks

Under the fixed-field result (2), the exact coefficient of the complete balanced disjoint family in (3) is 2E. If for each i one chooses R_i far enough into that individual field's asymptotic range, the normalized actual cross palette is arbitrarily close to 2E_i. Equation (18) therefore rules out a small-constant diagonal construction made from these full half-product disks in the covered towers.

This conclusion uses actual norm elements and the slab realization, not just the volume of an output envelope. In particular, asymptotic genus saturation has not been replaced by a claim that every norm-compatible element is integrally represented at finite radius.

It remains a fixed-field-leading-coefficient obstruction. There is no uniform threshold in (2) or (3). A construction with degree growing while radius stays below those thresholds is not excluded. Neither are arbitrary sparse subsets, different partitions, nonmaximal orders, ray-class restrictions, thin windows, non-CM realizations, or families for which the residue hypotheses have not been established.

Conversely, the companion's all-n trimming criterion says E_i->0 would have sufficed for a solution; (18) eliminates that sufficient mechanism in this family, not every possible mechanism.

## 7. Relation to the earlier finite-cutoff result

The earlier fixed-prime note, blob2148ac59c0a6867d53359fd9e0c66a977c8dcbb3, needed only the basic inequality and applied to arbitrary degree-growing totally real families for a fixed cutoff. The present theorem reaches the full infinite coefficient by adding the residue-limit identities and bounded-root-discriminant tail control.

These are distinct statements. One may not infer the present theorem merely by allowing the earlier fixed cutoff to grow with the field. The Euler/residue cancellation and the ramification accounting are the additional steps.

No further conjectural field-uniform norm-element asymptotic has been introduced.
