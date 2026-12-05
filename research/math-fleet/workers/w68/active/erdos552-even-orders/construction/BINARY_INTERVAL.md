# Exact regular graphs at consecutive orders in characteristic two

Let q=2ᵐ and let k be even with 2 ≤ k ≤ q−2. At **every** integer order

    kq ≤ N ≤ q²

there is a simple k-regular graph containing no four-cycle. Also, at every
order q²+1 through q²+q there is a simple q-regular graph containing no
four-cycle. The first statement gives complete bands of the registered
order problem for each fixed c≥1 and infinitely many even degrees.

## Switching into a partial column

Use the affine host of W103 and the companion note. Its old points (x,y),
(u,v) can be adjacent when distinct and y+v=xu. The required host
codegree bound holds over every field. Here all minus signs equal plus signs.

Fix a spare column a=1 in F=GF(q). On F excluding 1, the map

    σ(x) = 1 + 1/(x+1)

is an involution with unique fixed point 0. Indeed, adding 1 conjugates σ
to inversion on F×, whose only fixed element in characteristic two is 1.
It consequently pairs all q−2 members of F excluding 0 and 1. Select k/2
disjoint pairs. Their k columns are nonzero. The identity

    (x+1)(σ(x)+1) = 1,    hence xσ(x) = x+σ(x),

holds for every member of a selected pair.

Write N=tq+r, where k ≤ t ≤ q−1 and 0 ≤ r ≤ q. Use t=q−1,r=q when
N=q². Extend the k selected columns to any t old columns excluding 1 and
label their cyclic order with each selected pair in consecutive positions
(0,1), (2,3), and so forth.

If t>k, on the t cyclic column labels take the simple circulant with steps
±1 through ±k/2. The t>k condition gives k distinct nonzero steps. Lift
each column edge to its full perfect matching of affine edges. Each of the
tq old vertices has degree k. In particular every selected column pair is
a column edge. If t=k, instead lift all pairs of distinct old columns and
add the within-column reflection matching y ↔ x²+y in each old column x.
These columns are nonzero, so each reflection has no fixed point. The
cross-matching degree k−1 and the internal degree one give degree k.

Introduce (1,y) for any r distinct y in F. For each selected pair x,u=σ(x),
the points (x,x+y),(u,u+y) are both affine neighbors of (1,y). Their
second coordinates sum to x+u=xu, so their existing cross edge can be
removed. Join both of its endpoints to (1,y). The k/2 removed edges have
disjoint endpoints, and different y use disjoint old endpoints as well.
Each old vertex loses and gains the same number of edges. Each added
vertex has k distinct old neighbors. The final graph uses only edges of
the affine host, giving the four-cycle bound. This proves the entire
stated interval, including orders a bounded distance below block boundaries.

## Exact degree q above the square

For N=q²+r with 1 ≤ r ≤ q, start from the cross-matchings on all q full
columns, giving degree q−1. Choose r columns including 0 and give each a
center incident to its q points. In every other column x insert the
perfect reflection matching y ↔ x²+y, possible because x≠0. Every point
and every inserted center now have degree q. The host common-neighbor
calculation still applies. The usual even-factor decomposition in the
companion note also supplies any smaller even degree on these orders.

## Entire registered bands

Fix c≥1. Choose any even integer s in [c+3,2c+2]. Such an s always exists:
use c+3 for odd c and c+4 for even c. For any sufficiently large power
of two q set k=q−s. Then k is even, k≥2, and

    (k+c+1)² − kq = (2c+2−s)k + (c+1)² ≥ 0,
    k+c+3 ≤ q.

Every integer in the registered half-open band
[(k+c+1)²,(k+c+3)²) is therefore in [kq,q²]. For c=1 the choice s=4
gives all orders in [(k+2)²,(k+4)²) at k=2ᵐ−4. As m increases these
are infinitely many full bands. The registered H2 can still choose
different even degrees at the same c. The full-band conclusion proved
here assumes c≥1.

## Relation to the existing fleet arguments

W103's INTERVAL.md supplies the host and a minimum-degree interval;
its REGULAR_FACTOR.md supplies a paper criterion with a positive gap
between minimum degree and the desired regular degree. W18 gives,
among other examples, a q-regular symplectic graph at q²−1 for even q.
The construction above uses an explicit factor at every intermediate
order, including the exact-degree base at t=k. It requires no factor
existence criterion. This is a comparison to the pinned fleet sources.

- [W103 interval](https://github.com/tharunekam/math-work/blob/c2916d664b34002e22fd87e2d4ecc9f7f6acee67/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/INTERVAL.md)
- [W103 factor](https://github.com/tharunekam/math-work/blob/c2916d664b34002e22fd87e2d4ecc9f7f6acee67/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/REGULAR_FACTOR.md)
- [W18 regular competitor](https://github.com/tharunekam/math-work/blob/a0088ed29d4370d0b2885feef83fa4ae3257f398/research/math-fleet/workers/w18/runs/20261204-erdos552/notes/SAME_ORDER_REPAIR_LOCALIZATION.md)

## Independent finite checks

Run `PYTHONDONTWRITEBYTECODE=1 python binary_band.py > binary-certificates.json`.
For q=2,4,8,16 the script tests every allowed k and every allowed N
in both constructions, a total of 1,041 graphs. One verifier checks
endpoint uniqueness for all length-two paths. A second verifier counts
four-cycles independently by intersecting bitset neighborhoods. Both
verify regularity. The output groups ordered edge-list digests by q,k.

Generator SHA-256: `81dac556527c1465d31301461f8768a47198361baab6bc5a1d1affb8b3bd45ed`.
Receipt SHA-256: `76239fd0e9cef62e468a6d66e1e02a5fc32e38ccbdc4df737609478a56c2ab00`.
