# A finite recurrence for the complementary transform

For nonsquare boards, the positive-product comparison in the
[first-pole proof](uniform-first-pole-neighborhood.md) follows directly
from finite-state conditional probabilities. This formulation permits
formalization by induction on two indices. It also gives an independent
algebraic way to handle unit holding scales at saturation.

Use $m>k$, $n\ge k\ge2$, transposing if necessary. Put $\delta=1-u$,
$A_i=c_{i,0}$, $B_d=c_{k,d}$ for $1\le d<k$ and $B_k=0$. Write
\[
 R_{A,a}(\delta)=\frac{1-A+A\delta}{1-a+a\delta},\qquad
 R_{1,1}(\delta)=1
\]
where the second definition implements cancellation before evaluation.
The natural holding at $(i,d)$ has scale $a=c_{i,d}$ for $0\le d\le i$,
including $c_{i,i}=0$. Start with $S_{0,0}=1$. To form $S_{i,d}$ add
the following terms whenever their indicated predecessors exist:
\[
 \begin{aligned}
 &\frac{m-i+1}{m-d}\,R_{A_i,a}(\delta)S_{i-1,d}
       &&(d<i),\\
 &\frac{i-d+1}{m-d+1}\,R_{B_d,a}(\delta)S_{i,d-1}
       &&(d>0).
 \end{aligned}
\]
Then the complementary quotient satisfies
\[
 f(\delta)=\frac{F(1-\delta)}{J(1-\delta)}
 =\sum_{d=0}^k\frac{m-k}{m-d}S_{k,d}
             \prod_{j=d+1}^k R_{B_j,0}(\delta).
 \tag{1}
\]

**Proof.** At a regular point, let $U_{i,d}$ be the physical mass arriving
at $(i,d)$ multiplied by the holding transform at that state. Multiply it
by $\prod_{h=1}^i(1-A_hu)\prod_{j=1}^d(1-B_ju)$ to obtain $S_{i,d}$.
The ordinary forward recursion for $U$ has two incoming terms. A departure
from $(i-1,d)$ has probability $(m-i+1)/(m-d)$ and gains the new reference
factor $1-A_i u$. A death from $(i,d-1)$ has probability $(i-d+1)/(m-d+1)$
and gains $1-B_d u$. Both transitions also gain the holding factor
$(1-c_{i,d}u)^{-1}$ at their destination. At $(1,0)$ the row-departure
weight from the initial state is one. After the final row, departure from
$(k,d)$ has probability $(m-k)/(m-d)$ and the unused reference factors
are exactly those indexed by $d<j\le k$. This gives (1).
The derivation holds for real $0<u<1$ and hence as a rational identity.
At $u=1$ the recurrence for $S$ has finite values after the indicated
cancellations, even when the unnormalized forward masses have poles.

**Complex comparison by induction.** On a row-entry edge $a\le A_i$ by
monotonicity in $d$. On a death edge $a\le B_d$ by monotonicity in $i$;
at $d=k$ both are zero. A ratio with $a<1$ therefore has the form
$q+bG_a$, $q,b\ge0$, where $G_a(\delta)=\delta/(1-a+a\delta)$ and
$G_a(0)=0$. Fix $s>0$ and a complex $\delta$ satisfying the scalar
comparison $|G_a(\delta)|\le G_a(s)$ at all relevant scales. For every
scalar expression $X$ in the recurrence maintain
\[
 0\le X(0)\le X(s),\qquad
 |X(\delta)-X(0)|\le X(s)-X(0).
 \tag{2}
\]
Every individual ratio satisfies (2), including the constant canceled
ratio. The property is closed under addition with nonnegative real
weights. For products, (2) first gives $|Y(\delta)|\le Y(s)$, hence
\[
 \begin{aligned}
 |X(\delta)Y(\delta)-X(0)Y(0)|
 &\le (X(s)-X(0))Y(s)+X(0)(Y(s)-Y(0))\\
 &=X(s)Y(s)-X(0)Y(0).
 \end{aligned}
\]
Induction in increasing row and then death count, followed by terminal
padding and addition in (1), gives $|f(\delta)-f(0)|\le f(s)-f(0)$.
This proof needs neither an explicit path list nor a probability-space construction.

**Formalization boundary.** Keep (1) as an identity of rational functions
while clearing denominators and proving that the regularized recurrence
agrees with the existing physical transform on $|u|<1$. The existing
declarations WastlundQueueDeathReference.flux and
WastlundQueuePhysicalProducts.integral_eq_products give corresponding
queue and integral identities on their stated domains. Compute the endpoint
using the positive no-death-normalized rows of the first-pole proof.
Apply the scalar bound and (2) separately. To cover the closed complex
neighborhood outside $|u|<1$, use the identity with the natural numerator
as a rational or polynomial identity, retaining the unused internal pivots.
The ratio identities at a pole must be specialized only after regularization.

As a check on the indices and zero-scale branches, the $S$ recurrence
agreed in exact Gaussian rationals at all 656 real grid points
(including $\delta=0$) and all 1,640 complex grid evaluations in the
[independent replay grid](FIRST_POLE_INDEPENDENT_AUDIT.md).
This recurrence and the proof of (2) are ordinary mathematics.
