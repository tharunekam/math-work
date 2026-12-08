# Bounded residual Euler products

Let $N,D$ be positive integers, let $t\ge 1$, and let a list of positive
integers $p_1,\ldots,p_k$ have length $k\le M$. Write
$A=\prod_i p_i$ and $B=\prod_i(p_i+1)$, with empty products equal to one.
The defining equation is

$$
D t B=N(t-1)A.
$$

Every solution satisfies $t\le 2U_M$, where $U_0=N$ and
$U_{i+1}=2M U_i^2$. This bound is uniform in $D$ and in the factors.
When $t=2^a+1$, it gives $a\le\lfloor\log_2(2U_M-1)\rfloor$.
For the registered H1 residual equation, take $N=q^j$ and
$D=2^{k_0-1}$. The conclusion applies to the subfamily with at most $M$
residual primes. The registered hypothesis bounds their number by
$a+1-k_0$, so removing the dependence on $a$ is a further step.

## Bound from the smallest factor

If $L>0$ and $L\le p_i+1$ for every $i$, then

$$
1-\frac AB
=1-\prod_i\left(1-\frac1{p_i+1}\right)
\le\sum_i\frac1{p_i+1}\le\frac{k}{L}.
$$

The product inequality follows by adjoining one factor at a time, using
$1-xy=(1-x)+x(1-y)\le(1-x)+(1-y)$ for $x,y\in[0,1]$.
Multiplication by $LB$ yields the integer bound $LB\le LA+kB$.
This last form holds for $L=0$ as well.

Every solution has $t>1$ and $D<N$, since
$D/N=(1-1/t)A/B<1$. For a nonempty list choose $L=1+\min_i p_i$.
Since $N-D$ is a positive integer,

$$
\frac1N\le1-\frac DN
=\frac1t+\left(1-\frac1t\right)\left(1-\frac AB\right)
\le\frac1t+\frac{k}{L}.
$$

Thus $t>2N$ implies $L<2Nk$. Removing the minimum $p$ preserves the
equation with coefficients $N'=Np$ and $D'=D(p+1)$. In particular
$N'<2M N^2$. For $M\ge 1$ the sequence $U_i$ is nondecreasing.
After $i$ removals the current numerator is at most $U_i$. If the process
stops because $t\le2N'$ at that node, then $t\le2U_M$. If it exhausts the
list, the empty equation gives $t=N'/(N'-D')\le N'\le U_M$.
For $M=0$ the empty calculation applies immediately.

## Complete finite search

`residual_search.py` uses integer arithmetic and enumerates sorted factor
lists. Each node reduces $N,D$ by their gcd. It sends each $t\le2N$ to
a fixed-$t$ search. For the remaining values, it tries each possible least
factor $p<2Nk$, where $k$ is the number of available slots. The child
inherits the lower bound $t>2N$ from its parent. These disjoint ranges and
the sorted order give each solution a unique search path. With zero slots
the algorithm checks $t=N/(N-D)$ by integer division.

For fixed $t$, set $H=N(t-1)$, $G=Dt$, and $\delta=H-G$. If
$\delta<0$ there is no completion. If $\delta=0$ the unique completion is the
empty list. For positive $\delta$ and a nonempty completion, the smallest
factor must satisfy

$$
\left\lceil G/\delta\right\rceil\le p
\le\left\lfloor kH/\delta\right\rfloor-1.
$$

The lower bound follows from $(p+1)/p\le B/A=H/G$. The upper bound uses
$1-A/B=\delta/H\le k/(p+1)$. Empty intervals terminate a branch. Depth
decreases after every removal and all loops at a node are finite. The search
therefore terminates without constructing the often much larger global
bound $2U_M$. The search tree itself can still grow rapidly with $M$.

`binary=True` generates only $t=2^a+1$ with $a\ge0$.
`primes_only=True` uses exact trial division. `distinct=True` enforces
strictly increasing factors. An explicit `allowed` iterable restricts the
domain. Omitting it searches every positive integer or every prime.
`min_t` and `max_t` are inclusive. Repeated factors and the factor 1 are
valid in the general list problem. The finite-set application uses distinct
primes. The domain excludes $t=0$, for which truncated natural subtraction
would make the equation vacuous. $t=1$ never satisfies the equation.

## Reproduction

Run `python -S quantitative/verify_residual_search.py` from the project root.
The verifier tests finite factor domains by directly solving
$(NA-DB)t=NA$ for every enumerated list. It also checks the unrestricted
one- and two-factor search against a different procedure. For two factors
$p\le q$ at a fixed $t$, the equation becomes
$(\delta p-G)(\delta q-G)=GH$. Enumerating positive divisor pairs of $GH$
recovers all candidates. The tests check multiplicities, distinctness,
primality, target ranges, binary targets, and the empty list. Counts and
source hashes are recorded in `verification.json`.
