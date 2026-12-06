# Every finitary function is a Steiner polynomial

Let X be a finite Steiner triple system of order at least 13 in which each noncollinear triple generates an STS(13). Equip X with its idempotent Steiner quasigroup operation *. Every function from X^k to X, for any positive integer k, is represented by a quasigroup term with parameters from X. For the hypothetical 133-point geometry, four named constants suffice to represent all functions. Three never suffice.

## A single-point collapse from a Pasch configuration

Choose a Pasch with points A,B,C,D,E,F and lines ABC, ADE, FBD, FCE. Both possible 13-point planes contain a Pasch; their total counts are 8 and 13. The [line-word theorem](README.md) implies that every even permutation of X is a unary polynomial, since each point translation t_a(x)=a*x is one. In particular take the even permutations

```
σ = (A C E D)(B F)
τ = (A E D B)(C F)
h(x) = τ(x * σ(x)).
```

| x | A | B | C | D | E | F |
|---|---|---|---|---|---|---|
| σ(x) | C | F | E | A | D | B |
| x * σ(x) | B | D | F | E | A | D |
| h(x) | A | B | C | D | E | B |

Outside the configuration, both permutations fix x and idempotence gives h(x)=x. Thus h changes exactly F into B. An even permutation can send any ordered pair of distinct points to any other ordered pair. Conjugation supplies every elementary collapse, fixing every point except one prescribed argument and sending that argument to a different prescribed value. [Literal checks in both 13-point tables](pasch-collapse.json)

## Constructing arbitrary functions

Fix two values o and i as false and true. To test that x=a, choose b distinct from a. Compose the collapses that send every point other than a,b into b. Postcompose with an even permutation sending a to i and b to o. The resulting unary polynomial is exactly the desired indicator.

If u and v each take values in {o,i}, their product is o on (o,o), i on (i,i), and z=o*i on mixed inputs. Since z is a third point, postcomposition with the collapse z→o computes Boolean conjunction. Repeated conjunction computes the indicator of any prescribed input tuple in X^k. If that tuple should output q different from o, compose its indicator with an even permutation fixing o and taking i to q.

Finally use the binary polynomial J(u,v)=(u*o)*(v*o). The Steiner law gives J(o,v)=v and J(u,o)=u. Two functions with disjoint supports relative to o can therefore be united using J. The indicators for different tuples have disjoint supports. Joining the ones with desired value different from o, with the constant o available for empty support, represents any given function exactly.

## Number of named parameters in degree 133

Take three noncollinear points and a fourth outside their plane. These four generate the whole 133-point system. For completeness, a proper closed set of size v has at least v+1 exterior points: for x exterior the distinct points x*y as y ranges over the set are exterior and differ from x. Hence v≤66. For v>3, the planes on any fixed internal line partition its other v−3 points into tens. The numbers v(v−1)/6 of lines and v(v−1)(v−3)/1560 of planes are integers. Of 13,23,33,43,53,63 only 13 satisfies these two conditions. A closed set containing the chosen four points therefore cannot be proper.

Each parameter in the construction above is expressible by a term in the four generators, so these named constants suffice. Conversely, at most three named points generate a proper closed set (a point, a line or a 13-point plane, with a singleton also serving in the empty-parameter case). Every term evaluated at inputs from that closed set stays inside it. A constant function with output outside it witnesses the failure of arbitrary functional representation. The minimum is therefore exactly four.

The construction places an unrestricted algebraic condition on every putative solution. It leaves the existence of such a 133-point system open.
