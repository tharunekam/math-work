# Lifted pairs of Hill caps under rank-two changes

Let (p) be an exterior point of a 112-cap in `PG(6,3)`. Project from (p) onto `PG(5,3)`. Fix a Hill 56-cap (K) in the quotient. Consider the family in which the fibre over (x) has multiplicity `1_K(x) + 1_TK(x)`, where (T) is an invertible six-dimensional ternary linear map and `rank(T-I)=2`. The heights of all the points in the fibres are free.

**The only realizable patterns in this family have (TK=K).** They are full double lifts on a Hill cap. The separate vector-host incidence obstruction excludes every such lift from the proposed translation design. This result concerns a family of short-direction caps and does not classify all 112-caps or solve the registered problem.

## Counting the changes

Write `T = I + U A W`, with columns of (U) a fixed basis of the image two-space, rows of (W) a fixed basis of the annihilator of the kernel, and (A) in `GL(2,3)`. These three data determine the map uniquely. There are 11,011 image choices. For any fixed image, the numbers of choices of the annihilator of restriction rank 0, 1, and 2 are 130, 4,320, and 6,561. For those three ranks, precisely 48, 30, and 27 of the 48 choices of (A) give an invertible (T), by the test `det(I + A W U) != 0`. Thus the population has 3,446,299,857 maps.

A verified 20,160-element subgroup preserving (K) acts on the image and dual kernel spaces. The program takes representatives for this action and tests all 48 isomorphisms at each representative. Multiplicities sum to the independent population count. A quotient line cannot contain four singly occupied fibres: they would project four points of a plane cap from a point lying on no secant of those four. An external point of a four-point conic in `PG(2,3)` lies on one or two secants. Equivalently, the four lines from an exterior point cannot all be tangents to a conic. A direct coordinate check gives the same restriction, since after two heights are set to zero the two remaining heights must be nonzero, unequal, and nonopposite.

Only 1,693,279 maps pass this quotient-line condition. They are covered by 507 parameter representatives.

## Height certificates

Use the singleton height and the missing height of a double fibre as its ternary variable. For each quotient collinear triple, normalize the vectors as `z = a*x + b*y` and define the homogeneous linear form `a*h(x) + b*h(y) - h(z)`. It must vanish when one fibre is double and must be nonzero when all three are single. The image caps ensure that no quotient line has more than four points counted with multiplicity. A shear allows six basis heights to be set to zero.

| Result on the reduced equations | Parameter representatives | Invertible maps |
| --- | ---: | ---: |
| A required nonzero form vanishes identically | 494 | 1,685,684 |
| Four projective forms of one two-space must all be nonzero | 4 | 5,040 |
| Ternary nonzero requirements imply further inconsistent equalities | 8 | 2,240 |
| Identical quotient Hill caps | 1 | 315 |

For the third row, if `u`, `v`, and `u+v` are all nonzero in the ternary field, then `u-v=0`. Each of the eight systems has dimension 50 and 708 required nonzero forms. The rule gives 306 equalities of rank 50. Each of the 494 linear obstructions includes an explicit triple of quotient points in the machine receipt.

## Reproduction

In this directory, run the following commands.

```sh
node hill-rank-two-pair-screen.mjs generated-screen.json
node hill-rank-two-height-check.mjs generated-screen.json generated-heights.json
python3 hill-rank-two-independent.py generated-screen.json generated-heights.json
```

The Python verifier rebuilds the quotient and its linear dependencies, chooses its shear basis from the opposite point order, and implements ternary elimination using two bitsets per form. Its literal run checked all 507 classifications. The exact generated screen, height certificates and independent receipt are `hill-rank-two-pair-screen.json`, `hill-rank-two-heights.json`, and `hill-rank-two-independent.json`.
