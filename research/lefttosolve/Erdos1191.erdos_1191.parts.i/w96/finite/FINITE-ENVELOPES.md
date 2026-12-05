# Smallest feasible coefficient at each horizon

For a horizon $H$, take the minimum over all strictly increasing Sidon tuples $a_0,\ldots,a_{2^H}$ of
$$
d_H=\min_a\max_{0\le k\le H}\frac{a_{2^k}}{(k+1)4^k}.
$$
Allowing real coefficients makes the finite comparisons more informative. The minimum exists: use any one Sidon tuple to give a finite upper bound, which bounds every mark in every competing tuple. Powers of three supply one such tuple at every horizon. Truncation gives $d_H\le d_{H+1}$, and $a_1\ge 1$ gives $d_H\ge1$. The earlier [formal compactness equivalence](../../W69Certificates.lean) therefore says Erdős 1191(i) holds exactly when $d_H\to\infty$. If the coefficients stay bounded, choose one integer larger than their supremum and apply the equivalence.

| Horizon | Proved range for the minimum | Witness marks | Last mark | Source |
|---|---|---:|---:|---|
| 0 through 10 | $d_H=1$ | 1,025 at horizon 10 | 10,454,206 | [Construction and cap table](D1-H10.md) |
| 11 | $1\le d_{11}\le 5/4$ | 2,049 | 62,852,282 | [Witness](five-fourths-H11.json) · [Verification](five-fourths-H11-review.json) |
| 12 | $1\le d_{12}\le 261937/131072<2$ | 4,097 | 327,099,510 | [Witness](D2-H12.json) · [Verification](D2-H12-review.json) |

The horizon-eleven witness attains its largest individual ratio at $k=5$. The horizon-twelve witness attains it at $k=7$. These are upper bounds on the optimum. The coefficient-one witness and the lower bound $a_1\ge1$ give the exact optimum for every horizon through ten. All three tuples were exhaustively checked using their positive differences and independently using their unordered sums including doubles.

## What bounded optima would imply

Set $D_*=\sup_H d_H$. If $D_*<\infty$, there is an infinite increasing Sidon sequence attaining this bound at every dyadic rank. Indeed, for each $H$ choose a minimizing tuple and use the integral caps $\lfloor D_*(k+1)4^k\rfloor$. The [finite-prefix compactness theorem](../../W69Compact.lean) applies to these common caps. In particular the finite minimizing tuples need not extend each other. Conversely every infinite sequence with a finite bound $D$ gives $D_*\le D$ by truncation.

In this bounded case the resulting set has critical lower limit at least $\sqrt{\log 4}/(2\sqrt{D_*})$. For $x$ between the caps $D_*(k+1)4^k$ and $D_*(k+2)4^{k+1}$ it already contains at least $2^k$ positive marks through $x$, including the case where mark zero is discarded. Dividing by the increasing function $\sqrt{x/\log x}$ at the upper endpoint and sending $k$ to infinity gives the displayed constant. The finite bounds in the table leave $D_*$ undetermined.
