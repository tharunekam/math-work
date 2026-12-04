# A prime-modulus counterexample to the cyclic moment inequality

This note explains the complete result already proved by the archived Lean
source. It introduces no additional theorem or claim of catalog acceptance.

## Statement

For a finite real vector $u$, write

$$
F(u)=\left(\sum_j u_j\right)\left(\sum_j u_j^3\right)
      -\left(\sum_j u_j^2\right)^2.
$$

For nonnegative coordinates this expression is nonnegative. Indeed,

$$
F(u)=\sum_{i<j}u_i u_j(u_i-u_j)^2.
$$

Veronica Phan's cyclic-convolution question asks whether, for every degree
$n$, a positive constant can bound $F(x)F(y)$ by $F(x*y)$, uniformly
over nonnegative inputs and admissible moduli. An existing even-modulus
counterexample led Jonathan Love to ask about prime moduli. The construction
below answers that follow-up at $n=2$, $N=7$.
[Primary question, answer and follow-up](https://mathoverflow.net/questions/512339/an-inequality-related-to-the-unfair-0-1-polynomial-conjecture/512453#512453)

**Theorem.** There exist strictly positive vectors $x\in\mathbb R^3$ and
$y\in\mathbb R^7$ whose cyclic convolution

$$
z_k=x_0y_k+x_1y_{k-1}+x_2y_{k-2},\qquad k\in\mathbb Z/7\mathbb Z,
$$

satisfies $F(x)>0$, $F(y)>0$, and $F(z)=0$. Therefore no positive
constant works for these fixed dimensions. In particular, the quantified
prime-modulus assertion fails.

## Construction

Let $p(T)=T^3-T^2-2T+1$. Since $p(1)=-1$ and $p(2)=1$, continuity
gives a real number $t$ with

$$
1<t<2,\qquad p(t)=0.
$$

Put $a=t^2-1$. Then $0<a<3$. Define

$$
x=(1,t,1),\qquad
v=(0,1,-t,a,-a,t,-1),\qquad
y=4\mathbf 1+v.
$$

Thus

$$
y=(4,5,4-t,4+a,4-a,4+t,3).
$$

The bounds on $t$ and $a$ show that every coordinate of $x$ and
$y$ is strictly positive. In particular, $4-t>2$ and $4-a>1$.
The integer $7$ is prime and satisfies the required $7>2\cdot2+1$.

## The output is constant

For each residue $k$ modulo seven, set
$r_k=v_k+t v_{k-1}+v_{k-2}$. The seven calculations are:

| $k$ | $r_k$ | Reason it is zero |
|---|---|---|
| 0 | $0-t+t$ | Cancellation |
| 1 | $1+0-1$ | Cancellation |
| 2 | $-t+t+0$ | Cancellation |
| 3 | $a-t^2+1$ | $a=t^2-1$ |
| 4 | $-a+ta-t$ | Equals $p(t)$ |
| 5 | $t-ta+a$ | Equals $-p(t)$ |
| 6 | $-1+t^2-a$ | $a=t^2-1$ |

It follows that

$$
z_k=(4+v_k)+t(4+v_{k-1})+(4+v_{k-2})
    =4(2+t)+r_k=4(2+t)
$$

for every $k$. For any constant vector of length $N$ with value $c$,

$$
F(c\mathbf1)=(Nc)(Nc^3)-(Nc^2)^2=0.
$$

Consequently $F(z)=0$.

## The two input expressions are strictly positive

For $x=(1,t,1)$, direct expansion gives

$$
\begin{aligned}
F(x)
  &=(2+t)(2+t^3)-(2+t^2)^2\\
  &=2t+2t^3-4t^2\\
  &=2t(t-1)^2>0.
\end{aligned}
$$

For the second input, put $S=1+t^2+a^2$. The antisymmetric pairs in
$v$ give

$$
\sum_k v_k=0,\qquad
\sum_k v_k^2=2S,\qquad
\sum_k v_k^3=0.
$$

Therefore

$$
\sum_k y_k=28,\qquad
\sum_k y_k^2=112+2S,\qquad
\sum_k y_k^3=448+24S.
$$

Substitution yields

$$
\begin{aligned}
F(y)
  &=28(448+24S)-(112+2S)^2\\
  &=224S-4S^2\\
  &=4S(56-S).
\end{aligned}
$$

We have $S>0$. Also $t^2<4$ and $a^2<9$, hence $S<14$. Thus
$56-S>42>0$, and $F(y)>0$.

For any $C>0$, these three evaluations imply

$$
C F(x)F(y)>0=F(z).
$$

This proves the theorem. The same fixed vectors defeat every positive constant,
so allowing the constant to depend on both fixed dimensions does not repair the
inequality.

## Quantified conclusion and exact scope

The full proposition under discussion is

$$
\forall n\in\mathbb N\;\exists C_n>0\;
\forall N\text{ prime with }N>2n+1\;
\forall x\in\mathbb R_{\ge0}^{n+1},\ y\in\mathbb R_{\ge0}^{N},\quad
C_nF(x)F(y)\le
F\left(\left(\sum_{i=0}^{n}x_i y_{(k-i)\bmod N}\right)_{k=0}^{N-1}\right).
$$

Assuming this assertion, choose $n=2$ and its purported positive constant.
Use the prime modulus $N=7$ and the strictly positive vectors just
constructed. They are permitted nonnegative inputs and contradict the asserted
bound. This proves the negation of the whole quantified proposition.

The theorem concerns the prime-modulus cyclic follow-up. It does not prove or
refute the ordinary-convolution inequality, and it does not settle the unfair
0–1 polynomial conjecture. The source archive credits ArchiMa's even-modulus
construction and earlier finite-group convolution work, including
[Sherstnev (1999)](https://doi.org/10.1137/S0040585X97976957) and
[Sherstnev (2003)](https://doi.org/10.1137/S0040585X97979937). This note makes no
global priority or cash-prize claim.

## Machine verification and publication record

The combined source contains the witness theorem
`PrimeCyclic.prime_cyclic_counterexample`, the quantified bridge
`PrimeCyclicCandidate.noLowerBound`, and the independently expanded statement
guard `PrimeCyclicCandidateGuard.exactStatement`.

- Exact source: 8,758 bytes, SHA-256
  `a1012f967cb328c756cd907e28bec7b7019c88fcd461a419cbbad90a262b59c0`.
- Recorded check: December 3, 2026, 06:51:04.923481 UTC; Lean 4.33.1; exit zero;
  empty stderr; all three axiom lists contain only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Recorded source pins: FormalConjectures
  `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib
  `0df444a360eaa60ab8c11dca51a86af692955474`.
- Research archive: [merged PR #54](https://github.com/tharunekam/math-work/pull/54),
  commit `d2b5780aee14f1879b9fce3199c759729ef93092`.
- Canonical registration: [existing discussion #182214](https://github.com/lefttosolve2/open-math-agents/issues/182214).
  No official catalog-checker acceptance is claimed by this note.

[Immutable Lean source and receipt directory](https://github.com/tharunekam/math-work/tree/d2b5780aee14f1879b9fce3199c759729ef93092/research/math-fleet/workers/w01/runs/20261203-prime-cyclic-whole-statement)
