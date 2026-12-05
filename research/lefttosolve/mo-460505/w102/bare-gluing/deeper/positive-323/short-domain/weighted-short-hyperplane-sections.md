# A hyperplane divisibility condition for the 112 short directions

Assume a completion of the translation construction on the seven-dimensional vector space over `F3`. Let `C` be its 112 short projective directions and let `m(p)` be the number of compulsory vector host planes through `p`. The argument uses three established properties of this construction. A vector host has 13 projective directions, of which four are short. Every nonshort direction belongs to exactly one vector host. There are 1,093 directions in the ambient space.

There are 981 nonshort directions. Counting their incidences with the hosts gives 981 / 9 = 109 vector hosts and therefore 436 incidences between a short direction and a vector host.

For each projective hyperplane `H` of `PG(6,3)`, let `h(H)` count the vector hosts contained in `H`. Then

```text
sum over p in C ∩ H of (m(p) − 1) = 72 + 9 h(H).
```

The hyperplane has 364 points. A three-dimensional vector host meets the six-dimensional vector hyperplane in dimension two or three. These alternatives contribute four and thirteen projective points, respectively. Counting incidences by host gives `4 · 109 + 9 h(H)`. Counting them by point gives one for each nonshort point of the hyperplane and `m(p)` for every short point. Subtracting 364 yields the displayed identity.

The full signed weight is `436 − 112 = 324`. In particular, the hyperplane sums are congruent to zero modulo nine and are at least 72. If a short direction belongs to no vector host, its weight is −1. The divisibility assertion concerns an integer-valued point function and requires no extra assumption that each weight is nonnegative. In any proposed completed selection of 109 vector hosts and 112 short directions the quotient `(sum − 72) / 9` must recover the actual number of chosen hosts contained in each hyperplane.

There is a related check for any codimension-two projective flat `W`, which has 121 points. A host meets `W` in vector dimension one, two or three. Write `a(W)` for the number of hosts whose intersection has dimension at least two and `b(W)` for the number of contained hosts. The same double count gives

```text
sum over p in C ∩ W of (m(p) − 1) = −12 + 3 a(W) + 9 b(W).
```

For a partial choice of hosts, the omitted vector hosts must enter these equations as variables. Applying the completed identity to the already selected hosts alone would exclude valid partial configurations. These are necessary constraints on the specimen-323 search and on other specimens with the same vector-host parameters.
