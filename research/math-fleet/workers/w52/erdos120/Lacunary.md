# Thin exceptional scales and the cost of eliminating them

**Target.** For each strictly decreasing positive sequence with
$a_{n+1}/a_n\to0$, find a measurable set of positive Lebesgue measure
containing no nonconstant affine image of its range. This note proves a
conditional elimination criterion and an unconditional obstruction to a
possible deduction from existing gauge estimates. The conjecture remains
open. No claim of priority for these general real-analysis observations is made.

## Scope of the published results

Jiang and Xi, Theorem 1.1, assume a positive null sequence with
strictly positive lower limit of the adjacent ratios. They obtain a compact
avoiding set of measure arbitrarily close to one in the unit interval.
Their countable-family result has this hypothesis on each sequence. For
the strictly decreasing sequence here and any strictly increasing indices
$n_j$, the ratio $a_{n_{j+1}}/a_{n_j}$ is at most
$a_{n_j+1}/a_{n_j}\to0$. Reordering cannot repair this: a positive null
sequence listing points of this range, even with repeats, must eventually
cross each gap from at least $a_n$ to at most $a_{n+1}$. At the first
downward crossing its consecutive ratio is at most $a_{n+1}/a_n$.
For an infinite subsequence of increasing crossing times this tends to zero.
The theorem for bounded ratios therefore supplies no positive lower bound
on the outstanding range.
[Jiang and Xi (2026)](https://arxiv.org/abs/2610.11449)

Kulkarni and Mora Cuéllar prove near-full-measure avoidance outside
exceptional parameter sets, including stronger Hausdorff-gauge bounds for
specific sequences such as $1/n!$ and $\exp(-n^q)$ in their stated ranges.
Their assertions about measuring exceptional scales allow those sets to be
nonempty. The mixed-radix example below tests an attempted upgrade using
only the size of the exceptional set.
[Kulkarni and Mora Cuéllar (2026)](https://arxiv.org/abs/2611.15734)

## An elimination criterion with a quantitative cost

Let $K\subset\mathbb R$ be compact with positive measure and $A$ contain
at least two points. Define the set of surviving log-scales by

$$
D=\{\log|t|:t\ne0,\ \exists x,\ x+tA\subset K\}.
$$

The definition includes both signs. Each bounded closed slice of $D$ is
compact: the possible signed scales belong to a compact set separated from
zero, translations are bounded by fixing one member of $A$, and containment
in $K$ is an intersection of closed conditions. For integer $m\ge1$ set
$D_m=D\cap[-m-1,m+1]$ and
$\omega_K(\tau)=\sup_{0\le u\le\tau}|K\setminus e^uK|$.
Continuity of dilation in $L^1(\mathbb R)$ gives $\omega_K(\tau)\to0$.

Fix $0<\delta,\tau\le1$ and $k\ge1$. Set

$$
q=\min(1, |(D_m)_\delta|/\tau),\qquad
(D_m)_\delta=\{s:\operatorname{dist}(s,D_m)\le\delta\}.
$$

If

$$
(\lceil 2m/\delta\rceil+1)q^k<1,
$$

there exist $u_1,\ldots,u_k\in[0,\tau]$ such that
$F=K\cap\bigcap_{i=1}^k e^{u_i}K$ contains no affine copy with
log-scale in $[-m,m]$, and $|K\setminus F|\le k\omega_K(\tau)$.

**Proof.** Choose the $u_i$ independently and uniformly in $[0,\tau]$.
Every candidate log-scale $s$ lies within $\delta$ of a point $s_0$
of a grid on the slab with at most $\lceil 2m/\delta\rceil+1$ points.
Survival in $F$ implies $s-u_i\in D_m$, hence
$s_0-u_i\in (D_m)_\delta$ for all $i$. Each such event at a fixed grid
point has probability at most $q$, independently over $i$. The stated
bound makes the probability of any surviving grid point strictly below one.
The measure loss is bounded by the union bound on $K\setminus e^{u_i}K$.

Consequently, if such triples of parameters can be found for every slab
with $k_m\omega_K(\tau_m)<2^{-m-1}|K|$, the countable intersection of the
sets $F_m$ is compact, has measure at least $|K|/2$, and avoids every
nontrivial affine copy. All $F_m$ are formed from the same $K$.

For example it suffices that each compact $D_m$ have **lower box dimension
strictly less than one**. Along a sequence $\delta\downarrow0$ it then
has a $\delta$-cover of size at most $\delta^{-d_m}$, with a fixed
$d_m<1$. Its $\delta$-neighborhood has length at most
$C\delta^{1-d_m}$ along those scales. Choose the integer
$k_m>1/(1-d_m)$, next fix $\tau_m$ small enough for the measure budget,
and finally choose $\delta$ small along this sequence to beat the grid
factor. The dimension drops and all parameters may depend on $m$.

## A compact obstruction to a finite near-identity rescaling argument

There is a compact $D^*\subset[0,1]$ with both of the following properties.

1. For every fixed $0<\theta<1$ it has zero Hausdorff measure for
   $h_\theta(r)=r\exp((\log(1/r))^\theta)$ at small $r$.
2. For every finite $k\ge1$ there is $\varepsilon_k>0$ such that for
   **every** $u_1,\ldots,u_k\in[-\varepsilon_k,\varepsilon_k]$, there
   is $y\in D^*$ with $y+u_i\in D^*$ for every $i$.

Use integer radices $b_i=8+\lceil\log(i+2)\rceil$ for $i\ge1$, and
$M_n=\prod_{i=1}^n b_i$. Let $D^*$ consist of all mixed-radix series
$\sum_{i\ge1}x_i/M_i$ with $1\le x_i\le b_i-2$.
It is the continuous image of a product of finite sets. At depth $n$,
the allowed cylinders give a cover by $\prod_{i\le n}(b_i-2)$ intervals
of length $1/M_n$. Its total $h_\theta$-cost is at most

$$
\exp\!\left(-2\sum_{i\le n}b_i^{-1}+(\log M_n)^\theta\right).
$$

Since $\sum_{i\le n}1/b_i\ge n/b_n\gg n/\log(n+2)$ and
$\log M_n\le n\log b_n=O(n\log\log(n+3))$, the negative term dominates
for every fixed $\theta<1$. This proves property 1, including ordinary
Lebesgue nullity.

For property 2 include the offset $u_0=0$. Choose $N$ such that
$b_i>100(k+1)$ for all $i>N$. Fix any depth-$N$ cylinder with allowed
prefix digits. Put $\varepsilon_k=1/(8M_N)$. Write the fractional part of
each offset $u_j$ in its canonical mixed-radix expansion.
At level $i>N$, for a given offset digit $v_{j,i}$, the output digit of
$y+u_j\pmod 1$ has the form

$$
(x_i+v_{j,i}+c)\bmod b_i,\qquad c\in\{0,1\}.
$$

This follows by taking the floor of $M_i(y+u_j)$, where the sum of
the two fractional parts gives a carry of zero or one. For each $j$,
at most four choices of $x_i\pmod {b_i}$ can yield one of the forbidden
digits $0,b_i-1$ with either possible carry. This is an upper bound even
when some forbidden choices coincide. Avoid their union for all $j$.
At level $N+1$, also insist on
$\lceil b_{N+1}/3\rceil\le x_{N+1}\le\lfloor b_{N+1}/2\rfloor$.
This interval has more than $4(k+1)$ digits, so a choice exists even
there. Other tail levels admit independent choices by the same count.
The inclusion of $u_0$ forces all chosen digits of $y$ to be allowed
and rules out terminating or maximal-tail ambiguities for $y$.
The selected $y$ lies between $1/3$ and $2/3$ of the way across its
depth-$N$ cylinder. Therefore adding any $u_j$ stays inside that cylinder
without changing any prefix digit or wrapping around the endpoints of
$[0,1]$. All tail digits of every $y+u_j$ are allowed by the carry bound,
which proves property 2.

The compact set $\exp(D^*)\subset[1,e]$ therefore retains a common scale
under every sufficiently small list of $k$ positive multiplicative
perturbations, for each fixed $k$. The exponential map is bi-Lipschitz
on this interval and $h_\theta(Cr)=O_C(h_\theta(r))$, so the same gauge
conclusions hold for its scale image. This example is an abstract parameter
set. Realizing it as the scale set of copies inside a specified $K$ would
be a separate problem. Thus one can use finer incidence structure or
non-near-identity transformations, but the stated gauge bounds alone do
not justify the finite nearby-dilation step.
