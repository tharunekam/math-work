# Erdős 1082(i), checkpoint 43

This closes the first previously inconclusive unary word in the original 179-row search. The word is `0110100110110` with marked sites `[0,1,2,3,4]` and mask 19. The claim is conditional on W05's 18-site model, its 13 labelled diameter endpoints, and the inherited rank intervals. Four assignments survived checkpoint 40.

## Six fixed anchors

The six endpoints labelled 1, 2, 3, 7, 8, 9 have known pair distances. An exterior point with unknown position X must satisfy three linear equations relating its six squared distances to these anchors. Subtract its squared distance to the first anchor and expand each square. The resulting vector lies in the two-dimensional column space of the anchors' Gram matrix. Every coefficient is a polynomial in the squared tangent half-angle t after a common positive scaling.

The three distance ranks missing from the anchor table are shared by every exterior site. The verifier enumerates their allowed assignments in the original rank intervals, enforces the linear equations and the squared-radius identity, and checks the allowed distances between exterior sites. It uses polynomial minors, Cramer's rule with explicit handling of a zero pivot, polynomial gcds, and exact counts of roots. It counts roots on the inherited interval 0 < t < 1/16. This interval also follows from the strict ordering of the five known lengths. The rank-7 distance is below the diameter, giving t < 1. Ordering the smallest two known lengths then gives t < 1/3. The next required squared-length difference has numerator (3t−1)(3t³−27t²+33t−1). The cubic is positive on [1/16,1/3], so this difference cannot be positive there.

## The only local possibility

Three of the four assignments give no compatible placement of the thirteen endpoints. For the fourth, every exterior rank pattern is forced and the only possible parameter satisfies

```
17t⁸ − 680t⁷ + 6188t⁶ − 19448t⁵ + 24310t⁴ − 12376t³ + 2380t² − 136t + 1 = 0.
```

The verifier checks irreducibility and the single root in the allowed interval. All eight squared distances are then fixed in the corresponding degree-eight number field. Each point distinct from the six anchors chooses one of eight distances to each of the first three. Exactly 11 of the 512 ordered triples pass the squared-radius test and admit the required distances to the other three anchors. Since the three anchor points are noncollinear, the three distances specify at most one point. Thus there are at most 6 + 11 = 17 points. The word cannot extend to 18.

The certificate gives the stage counts, the single residual pattern and all eleven distance signatures. Its receipt records both immutable inputs, the exact command and the hash of its output. This is an exact computational exclusion of one word. The complete registered conjecture has further cases.
