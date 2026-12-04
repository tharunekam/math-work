# Fixed-prime CM sieve estimates: a Tsfasman–Vlăduţ obstruction

Status: ordinary mathematical deduction, independently checked against primary sources; not a Lean theorem and not a solution of Erdos661. Root owns repository refs. This document only concerns the specified sieve estimate, not a lower bound for an actual distance palette.

## 1. Primary input and normalizations

Tsfasman–Vlăduţ, *Infinite Global Fields and the Generalized Brauer–Siegel Theorem*, arXiv:math/0205129v1 (13 May 2002), p.7 Corollary C, state unconditionally, for any asymptotically exact family,
\[
 \sum_q\phi_q\frac{\log q}{q-1}
 +c_R\phi_{\mathbb R}+c_C\phi_{\mathbb C}\le1,
 \quad
 c_R=\frac\gamma2+\log(2\sqrt\pi),\quad
 c_C=\gamma+\log(2\pi).
\]
Here \(g_i=\log\sqrt{|\Delta_i|}\) and \(\phi_q=\lim N_q(F_i)/g_i\). Their stronger unconditional Proposition 3.1, p.22, is discussed in §5. No GRH version is used.
Primary PDF: https://arxiv.org/pdf/math/0205129
Published: Moscow Mathematical Journal 2 (2002), 329–402.

For a totally real field \(F\) of degree \(d\) and a quadratic CM extension \(K/F\), use ordinary complex coordinates on \(\mathbb C^d\). Then
\[
 \operatorname{covol}O_K=2^{-d}\sqrt{|\Delta_K|},
 \qquad \operatorname{covol}O_F=\sqrt{\Delta_F}.
\]
The previously proved window inequality gives the unsieved output-envelope factor
\[
 E(K/F)=\left(\frac2\pi\right)^d
         \sqrt{\frac{|\Delta_K|}{\Delta_F}}.
\]
This is an envelope factor; it does not count the attained norm values.

By the discriminant tower identity,
\[
 |\Delta_K|=\Delta_F^2 N_{F/\mathbb Q}\mathfrak d_{K/F},
\]
so, writing \(g_F=\frac12\log\Delta_F\),
\[
 \log E(K/F)\ge g_F+d\log(2/\pi).
 \tag{1}
\]

For any finite set \(S\) of prime ideals of \(F\) inert in \(K\), define the local sieve gain
\[
 G(S)=\prod_{\mathfrak p\in S}\left(1+\frac1{N\mathfrak p}\right).
 \tag{2}
\]
The reciprocal of each factor is the local density of even valuation. Sawin’s §7 of arXiv:2605.20695v1, pp.13–14, explicitly studies this proposed inert-prime saving and its discriminant cost. The calculation below makes a fixed-prime limitation precise using a separate theorem, without interpreting independence heuristics as a proof.
Primary: https://arxiv.org/pdf/2605.20695v1

## 2. Precise theorem for a fixed norm cutoff

Let \(F_i\) be totally real fields with degrees \(d_i\to\infty\), and let \(K_i/F_i\) be quadratic CM extensions. Fix a finite real number \(B\ge2\). For each \(i\), choose any set \(S_i\) of prime ideals of \(F_i\) with norm at most \(B\) that are inert in \(K_i\). Then
\[
 \liminf_{i\to\infty}
 \frac{\log E(K_i/F_i)-\log G(S_i)}{d_i}
 \ \ge\
 c_0:=\frac\gamma2+\log\frac4{\sqrt\pi}
 =1.102537250645957\ldots .
 \tag{3}
\]
In particular, the finite-prime sieve upper envelope \(E/G\) grows at least exponentially on the scale of the degree. Restricting to fewer than all primes of norm at most \(B\) cannot improve this estimate.

### Proof when \(g_i/d_i\to L<\infty\)

Pass to an asymptotically exact subsequence. Since the family is totally real,
\(\phi_{\mathbb R}=1/L\) and \(\phi_{\mathbb C}=0\). Put
\(\alpha_q=\lim_iN_q(F_i)/d_i=L\phi_q\). The unconditional basic inequality yields
\[
 \sum_q\alpha_q\frac{\log q}{q-1}+c_R\le L.
 \tag{4}
\]
For every \(q\ge2\),
\[
 \log(1+1/q)\le 1/q<\frac{\log q}{q-1};
\]
the second inequality follows from \(\log q>1-1/q\). Hence
\[
 \begin{split}
 \limsup_i\frac{\log G(S_i)}{d_i}
 &\le\sum_{q\le B}\alpha_q\log(1+1/q)\\
 &\le L-c_R.
 \end{split}
 \tag{5}
\]
Together with (1) this gives \(c_R+\log(2/\pi)=c_0\).

### Removing the bounded-root-discriminant assumption

For fixed \(B\), the finite sum
\[
 d_i^{-1}\sum_{N\mathfrak p\le B}\log(1+1/N\mathfrak p)
\]
is bounded independently of \(i\): for each rational prime \(p\),
\(\sum_f fN_{p^f}(F_i)\le d_i\). Thus along any subsequence with
\(g_i/d_i\to\infty\), the left side of (3) tends to \(+\infty\).

If (3) failed, choose a subsequence witnessing failure. It has a further subsequence on which \(g_i/d_i\) either tends to infinity or has a finite limit. The first case was just excluded; the second case admits an asymptotically exact further subsequence and is covered by (4)–(5). This proves (3) for the stated general family.

This passage does not require a nesting assumption on the fields. The hypothesis \(d_i\to\infty\) ensures the relevant discriminants tend to infinity; repeated isomorphism classes can be discarded.

## 3. The iterated-limit version

If \(g_i/d_i\to L<\infty\) and all \(\alpha_q\) exist, then
\[
 \sum_q\alpha_q\log(1+1/q)\le L-c_R.
 \tag{6}
\]
The sum is convergent by (4). Therefore the same obstruction survives the iterated limit
\[
 i\to\infty\quad\hbox{first for every fixed cutoff }B,
 \qquad B\to\infty\quad\hbox{afterwards}.
\]
No inert-prime splitting limits are necessary for this upper bound: all prime ideals have already been allowed.

The finite-cutoff result also holds for a slowly growing cutoff \(B_i\) if a separate argument proves that its contribution above every fixed cutoff is negligible on the degree scale, or otherwise justifies convergence to the series in (6). Such a tail statement is an additional hypothesis.

## 4. What this does not prove

### Arbitrary growing cutoffs

One may not replace the iterated limits by an arbitrary \(B_i\to\infty\). For each fixed quadratic extension, the inert primes have Dirichlet density one half and their reciprocal-norm sum diverges. Thus, with no relation imposed between \(B_i\), the field, and the final radius, \(G(S_i)\) can be made as large as desired by choosing a sufficiently enormous finite cutoff.

This does not contradict (3): its cutoff is fixed before taking the degree limit. Nor does an enormous unnormalized finite-prime product alone provide a distinct-distance construction. One must also make the lattice-counting or sieve error small at a radius compatible with that cutoff and with the target normalization.

### The required logarithmic normalization

A sieve using only a fixed finite set of primes gives a fixed density factor. For a fixed field and fixed finite \(S\), a bound of size
\[
 \text{constant}\cdot n/G(S)
\]
does not become \(o(n/\sqrt{\log n})\) merely by letting the radius grow. Relative to the desired scale it carries the extra factor \(\sqrt{\log n}\).

The full Landau-type logarithm comes from primes whose relevant range grows with the norm bound. Its renormalized Euler constant is a different object from (2). A theorem about its field dependence requires additional analytic input, including any principal-ideal, unit, or genus factors. Corollary C alone does not supply this input.

### Actual distance sets

Even if the sieve upper-envelope estimate \(E/G\) is large, the actual set of represented relative norms might be much smaller. Consequently (3) rules out a particular finite-prime upper-bound mechanism; it is not a lower bound for \(|\Delta(A,B)|\), not an obstruction to arbitrary subsets, and not a proof that growing CM fields cannot yield a construction.

## 5. Optional stronger constant, still unconditional

Proposition 3.1 of the same primary paper gives
\[
 \sum_q\phi_q\,2\log q\sum_{m\ge1}\frac1{q^m+1}
 +(c_R+\tfrac12)\phi_{\mathbb R}
 +(\gamma+\log4\pi)\phi_{\mathbb C}\le1.
\]
Its nonarchimedean coefficient also dominates \(\log(1+1/q)\). Indeed,
\[
 2\log q\sum_{m\ge1}\frac1{q^m+1}
 \ge\frac{2\log q}{q+1}>\log(1+1/q)
 \quad(q\ge2).
\]
For the last inequality, \((1+1/q)^{q+1}\le(3/2)^3<4\le q^2\), using the decreasing function \((1+1/x)^{x+1}\) on \(x\ge1\). Its logarithmic derivative is
\(\log(1+1/x)-1/x<0\).

The proof of §2 therefore gives the stronger lower limit
\[
 c_0+\tfrac12=1.602537250645957\ldots
\]
under the same fixed-cutoff hypotheses. The weaker Corollary C version already suffices to show an exponential gap and is easier to compare with the originally proposed calculation.

## 6. Review conclusion

The proposed unconditional constant and finite-prime argument are valid, with the scope and order of limits stated above. The stronger unconditional inequality even increases the gap by \(1/2\) per degree. The remaining actual-norm-density question is not disposed of by this result.
