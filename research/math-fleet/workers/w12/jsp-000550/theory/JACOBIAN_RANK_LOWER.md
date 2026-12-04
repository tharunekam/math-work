# Unconditional Mordell–Weil rank lower bounds for all seven length-five Jacobians

Let $C_{a,b}$ be the smooth projective genus-two curve with affine equation
$$
 z^2=f(t)=9a^2t^6+16ab t^5-50ab t^3+16ab t+9b^2 .
$$
This is the discriminant quotient of the length-five product equation in the centered direction $t=y/x$. The upper infinite point $O$ with $z/t^3=3a$ is rational. Write $J_{a,b}$ for its Jacobian.

| $b/a$ | Proven lower bound for $\operatorname{rank}J_{a,b}(\mathbb Q)$ | Directions $t$ of independent classes $[P-O]$ | Prime of irreducible sextic reduction |
|---:|---:|:---|---:|
| 2 | 3 | $-1,1,2$ | 7 |
| 3 | 3 | $-1,1,-2$ | 7 |
| 4 | 4 | $-1,1,-2,2$ | 7 |
| 6 | 5 | $-1,1,-2,2,-1/2$ | 11 |
| 12 | 5 | $-1,1,-2,2,-1/2$ | 7 |
| 3/2 | 4 | $-1,1,-2,2$ | 7 |
| 4/3 | 4 | $-1,1,-2,2$ | 11 |

Thus none of the seven Jacobians meets the strict rank-below-genus hypothesis of classical Chabauty–Coleman. These are lower bounds; they do not determine the exact Mordell–Weil groups or exclude elliptic Chabauty, covering collections, or another method on a different curve. They do not settle the LCM collision problem.

## Certificate argument

The sextic has irreducible reduction of degree six at the prime in the last column. Consequently it is irreducible over $\mathbb Q$. For a genus-two double cover with six branch roots, each nonzero geometric two-torsion class corresponds uniquely to an unordered pair of distinct branch roots (equivalently to a nonzero even subset modulo complement). Since Galois acts transitively on the six roots, no unordered pair can be Galois-invariant. Thus $J_{a,b}(\mathbb Q)[2]=0$; any rational torsion class has odd order.

Choose an odd prime $p$ of good reduction, and two distinct roots $r,s$ of $f$ modulo $p$. The function $H=(t-r)/(t-s)$ on the reduced curve has divisor $2(W_r-W_s)$, where $W_r,W_s$ are the two indicated Weierstrass points. For any degree-zero divisor over $\mathbb F_p$ with disjoint support from these points, evaluation of $H$ followed by the quadratic character is multiplicative. If such a divisor is principal, the character is trivial by Weil reciprocity: for $\operatorname{div}(g)$ its value before taking the character is $g(W_r)^2/g(W_s)^2$.

For a selected rational point $P=(n/q,z/q^3)$, evaluate on the reduction of $P-O$. At $O$ the value of $H$ is 1. If both homogeneous factors are nonzero modulo $p$, the character is the quadratic character of
$$
 (n-rq)(n-sq)\pmod p,
$$
because inversion does not change a quadratic character. This formula also works when $p\mid q$ since both factors then reduce to $n$ and the resulting value is a nonzero square. Multiple certificate primes and pairs of roots provide binary rows, one column per selected rational point. The bit 1 denotes a nonsquare.

If an integer combination of these divisor classes were torsion, multiplying by its odd order would give the zero rational class. Specialization to each certificate prime gives a principal divisor class, so each character row annihilates the integer coefficient vector modulo 2. The certificate matrix has full column rank over $\mathbb F_2$. Therefore every coefficient is even. The halved relation remains a torsion relation, since if twice a class is torsion then that class is torsion. Repeating forces every coefficient to be zero. This proves independence modulo torsion.

For example, at ratio 2 the three point directions are $-1,1,2$. The triples $(p,r,s)=(59,45,48),(61,43,55),(127,40,55)$ give the binary rows $(0,0,1),(1,1,1),(1,0,1)$ respectively. Their rank is three. The JSON supplies all rational numerators $z$, prime/root triples and binary rows for the other six certificates as well.

## Reproduction

    python3 jacobian_rank_lower.py
    python3 verify_jacobian_rank_lower.py

Both programs use the Python standard library. The verification no longer searches for points or primes: it checks all stated point coordinates by direct substitution, checks squarefreeness and the given roots, independently excludes every monic factor of degree one through three at the irreducibility prime, reconstructs character rows by explicit square tables, and checks every nonzero subset of selected columns. The largest certificate uses five points.
