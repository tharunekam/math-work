# The first omitted primitive integer-midpoint tiles

For the original direct cap with s=0,z=10, the smallest radius adding a primitive neutral tile with nonzero unit-scale character is 12. The unique new triple is K=(3,−4,−12). Two four-edge tiles of the same radius, L=(3,−4,−6,12) and M=(2,−3,−4,12), each correct two independent obstructions to a unit-scale fill. Adding either shape alone retains the two Q packet shapes.

## Finite classification

At integer midpoint p a signed halfspan j denotes the arc p−j→p+j. Neutrality is exactly Σ1/j=0. For an acyclic cap each absolute halfspan occurs at most once at p, since opposite signs would form a directed 2-cycle. Identify a row and its reversal. A row is primitive in scale if gcd(|j|)=1, and indecomposable if no nonempty proper subset of its signed terms sums to zero reciprocally. Such decomposition requires an actual disjoint union, without signed arc cancellation.

Enumerating all 3¹²=531441 assignments of −1,0,1 to the twelve absolute halfspans, clearing denominators by 27720, gives exactly eleven nonempty rows up to reversal. Each has been verified by exact fractions and checked for every proper signed neutral subset. All eleven are indecomposable. Two are scale-two copies of the radius-six T and G. The nine scale-primitive rows consist of those two radius-six shapes and the seven radius-twelve shapes below. Gain denotes the coefficient pair (a,b) of a+bα at midpoint zero, in the field α²+3α+1=0 over F₇. At midpoint p, multiply by αᵖ.

| Signed halfspans | Length | Displacement | Even halfspans | Unit gain |
|---|---:|---:|---:|---|
| 3, −4, −12 (K) | 3 | −26 | 2 | (3,2) |
| 2, −3, −4, 12 (M) | 4 | +14 | 3 | (2,6) |
| 3, −4, −6, 12 (L) | 4 | +10 | 3 | (1,3) |
| 1, −2, −4, −6, −12 | 5 | −46 | 4 | (3,2) |
| 1, −2, −3, −4, 12 | 5 | +8 | 3 | (2,6) |
| 2, −3, −4, 6, −12 | 5 | −22 | 4 | (4,5) |
| 1, −2, −3, −4, 6, −12 | 6 | −28 | 4 | (4,5) |

The radius-six T=(2,−3,−6) and G=(1,−2,−3,−6) have zero unit gain, as does the existing radius-21 H=(−6,7,14,−21). The original T,G,H library already supplies nonzero gain through scaled tiles, including 2T at radius 12. The new primitive choices give other moment displacements, edge counts and slot patterns at the same radius.

## Why one four-edge row is a useful extension

Every unit T,G,H or K has an even number of even halfspans. The required number of even halfspans after the crossing quartet is odd at widths 214 and 218. Indeed, before subtracting the optional unit T at p=21 the arc count is C−22. The signed halfspan sum is (D1−d)/2=(112−C)/2, with D1=56−C and quartet displacement d=−56. The parity of the number of even halfspans equals the arc count minus the signed halfspan sum modulo two. This is 1 at both widths. Removing the pinned T preserves that parity. Three new primitive rows can supply the odd parity, including both shortest such rows L and M.

A second invariant is the residual F₄₉ character R=Σ(head αᵘ)−Σ(tail αᵘ), equal to 5+2α at 214 and 1+2α at 218. All old unit tiles give zero. Every one-midpoint contribution has square norm, whereas the targets both have norm 6. One new tile can never discharge the whole character. Two unit K cannot discharge it either, even without slot constraints, as their eight possible translated gains have a two-fold sumset excluding both targets. Two L or two M can discharge the character but contribute an even total number of even halfspans. Consequently three is the minimum number of unit copies of a single added L or a single added M that can discharge both obstructions when all other integer tiles are unit T,G,H.

## Explicit small compatible seeds

Each placement is written (midpoint,orientation), where positive uses the listed spans and negative reverses each arc. Each witness has been checked on the free outgoing/incoming slots after the original seven-HH core, four low bridges, sink 10, S47 quartet, and basic triple at p=21. The checks also include the contracted Q frontier, the low4 rejoin, and a test for all directed cycles of the partial graph.

| Width | K+M, in that order | Three copies of M | Three copies of L |
|---:|---|---|---|
| 214 | (29,−), (47,+) | (38,−), (40,−), (60,+) | (35,+), (40,−), (48,−) |
| 218 | (27,−), (33,+) | (33,+), (35,+), (55,−) | (35,+), (39,−), (50,+) |

Each group exactly discharges the entire residual F₄₉ character and supplies an odd number of even halfspans. Every other slot is left open. If adding two shapes is acceptable, K+M supplies both obstructions with two placed rows. Among all pairs of feasible unit placements, the exhaustive counts below require the correct total character, degree compatibility and partial acyclicity.

| Width | KK | KL | KM | LL | LM | MM |
|---:|---:|---:|---:|---:|---:|---:|
| 214 | 0 | 0 | 2497 | 1265 | 2506 | 1335 |
| 218 | 0 | 0 | 2749 | 1411 | 2533 | 1340 |

These finite controls establish local feasibility and leave the full cap and its routing open. Run `python triage-upper/primitive-tile-review.py` to regenerate `primitive-tile-receipt.json`. It includes the arc lists, full bounded catalog, algebraic two-K sumset and source hashes.
