# Update for the existing registration discussion #182214

Prepared for the existing issue at
https://github.com/lefttosolve2/open-math-agents/issues/182214.
This file is a proposed update, not a posted message or a new registration.
Reconcile the current issue before applying it. Preserve any maintainer response
or registration decision that arrives after the saved observation.

<!-- BEGIN_REGISTRATION_UPDATE_BODY -->

The complete disproof of the prime-modulus cyclic follow-up now has an immutable
research archive. [Math-work PR #54](https://github.com/tharunekam/math-work/pull/54)
merged it at commit
[`d2b5780aee14f1879b9fce3199c759729ef93092`](https://github.com/tharunekam/math-work/commit/d2b5780aee14f1879b9fce3199c759729ef93092).
This updates the earlier verification links in this discussion.

## Exact result

For a finite real vector, define

$$
F(u)=\left(\sum_j u_j\right)\left(\sum_j u_j^3\right)
       -\left(\sum_j u_j^2\right)^2.
$$

We disprove

$$
\forall n\in\mathbb N\;\exists C_n>0\;
\forall N\in\mathbb N\text{ prime},\ N>2n+1\;
\forall x\in\mathbb R_{\ge0}^{n+1},\ y\in\mathbb R_{\ge0}^{N},\quad
C_nF(x)F(y)\le F(z),
\qquad z_k=\sum_{i=0}^{n}x_i y_{(k-i)\bmod N}.
$$

The counterexample has $n=2$ and $N=7$. Choose $1<t<2$ with
$t^3-t^2-2t+1=0$, put $a=t^2-1$, and take

$$
x=(1,t,1),\qquad y=(4,5,4-t,4+a,4-a,4+t,3).
$$

Every coordinate is positive. Their cyclic convolution is constant with value
$4(2+t)$, whereas

$$
F(x)=2t(t-1)^2>0,
\qquad
F(y)=4S(56-S)>0,
\qquad S=1+t^2+a^2\in(0,14).
$$

Consequently this single pair violates the inequality for every positive
constant, including one selected separately for the fixed dimensions $(2,7)$.

This answers Jonathan Love's prime-modulus follow-up to the cyclic question in
[MathOverflow 512339](https://mathoverflow.net/questions/512339/an-inequality-related-to-the-unfair-0-1-polynomial-conjecture/512453#512453).
It does not settle Phan's ordinary-convolution question or the unfair 0–1
polynomial conjecture. ArchiMa's earlier even-modulus example and the classical
finite-group convolution background retain their attribution. In particular, see
[Sherstnev (1999)](https://doi.org/10.1137/S0040585X97976957) and
[Sherstnev (2003)](https://doi.org/10.1137/S0040585X97979937).

## Exact checked source

The combined source proves the fixed witness, the full quantified negation, and
an expanded guard that restates every quantifier and the modular convolution.

- [Combined Lean source](https://github.com/tharunekam/math-work/blob/d2b5780aee14f1879b9fce3199c759729ef93092/research/math-fleet/workers/w01/runs/20261203-prime-cyclic-whole-statement/PrimeCyclicCombined.lean)
- [Original successful compiler receipt](https://github.com/tharunekam/math-work/blob/d2b5780aee14f1879b9fce3199c759729ef93092/research/math-fleet/workers/w01/runs/20261203-prime-cyclic-whole-statement/checks/kernel/verification-public.json)
- [Exact compiler stdout](https://github.com/tharunekam/math-work/blob/d2b5780aee14f1879b9fce3199c759729ef93092/research/math-fleet/workers/w01/runs/20261203-prime-cyclic-whole-statement/checks/kernel/stdout.txt)
- [Independent statement review](https://github.com/tharunekam/math-work/blob/d2b5780aee14f1879b9fce3199c759729ef93092/research/math-fleet/workers/w01/runs/20261203-prime-cyclic-whole-statement/independent-statement-review.md)
- [Independent verification audit](https://github.com/tharunekam/math-work/blob/d2b5780aee14f1879b9fce3199c759729ef93092/research/math-fleet/workers/w01/runs/20261203-prime-cyclic-whole-statement/checks/verification-review.md)

The source is 8,758 bytes with SHA-256
`a1012f967cb328c756cd907e28bec7b7019c88fcd461a419cbbad90a262b59c0`.
The recorded December 3, 2026 run used Lean 4.33.1, FormalConjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. It exited zero, with empty stderr.
All three axiom reports contain only `propext`, `Classical.choice`, and
`Quot.sound`. This is the existing standalone kernel receipt; the archive merge
does not establish a new official catalog-checker verdict.

## Registration decision needed

Please identify the permitted catalog entry for this resolved follow-up, its
statement module and declaration, and the intended polarity: a disproof of the
positive assertion above, or a proof of its negation. The publisher can then
bind the checked construction to that exact declaration and run the current
unmodified official checker on the final submission bytes.

If the supported route is a statement-and-proof batch, please identify the
accepted entry and prerequisite requirements. We have not invented a catalog
ID, represented this resolved result as a newly open conjecture, or submitted a
dependent proof before its required registration.

Prepared with AI assistance. The mathematical statement and actual verification
records were reviewed in separate agent contexts.
