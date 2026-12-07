# All disjoint-double, rank-six signed models for the square-282 histogram

Consider a regular ternary incidence design with a weight-twelve pivot and nonpivot multiplicities (8,3,22,4). Let K be the span of the six double-maximum quadrangles together with the three weight-two marks. This calculation assumes dim K = 6 and that no pair of double planes with disjoint maxima shares a marked point. It completes the original-coordinate signed-core enumeration for all 64 normalized layout/sign combinations. Every possible pivot inside K is excluded. An exterior pivot leaves 392 labelled affine matching problems, grouped into 34 by explicit invertible transformations.

## The source and the physical coordinates

The six four-point projective quadrangles, labelled by their two maxima, use sixteen distinct positive marks. The first four labels are maxima, 4 through 11 are the eight lights, and 12 through 15 have unspecified larger weight. The source of ten signed ternary coordinates and the full 64-layout partition are in `standard-ten.txt`, at 6dc3899f5f50269d901e20fd33aa70843adc1aff. The four maxima and eight lights contribute positive covariance. The three independent weight-two columns are its negative factors. Thus the physical sum of the first twelve outer products has the form LLᵀ, with L of rank three. There is only one set of three projective factor axes: an isometry of the three-dimensional standard dot product permutes the signed coordinate vectors, since they are its only six vectors of norm one.

Two opposite quadrangles can be normalized as complementary three-dimensional spaces. Indeed their planes cannot intersect in an ordinary point (an ordinary point belongs to only one such host) or in a positive point under this disjoint-intersection assumption. Three independent signed vectors in each fix a six-dimensional physical basis. Each other quadrangle is described by one nonzero vector x and a second vector sx+δ, where s is ±1 and δ is determined by its maximum rays. If the two mixed slots contribute two lights, their outer products have sum −(x−sδ)(x−sδ)ᵀ−δδᵀ. With one light the variable contribution is xxᵀ; with none it is zero. The 729-entry physical point enumeration keeps signed x until the final normalized four-tuple.

Diagonalize the constant symmetric form into a nonsingular form J of rank r and a radical of dimension 6−r. Let V and W consist of the active variable columns in these respective coordinates, and D be the invertible diagonal matrix of their coefficients. Elimination on the bordered matrix shows that
```
[ 0    W                  ]
[ Wᵀ  −D⁻¹ − Vᵀ J⁻¹ V ]
```
must have rank 3+k−r, where k is the number of active columns. For target rank zero, W vanishes and all entries of D⁻¹+Vᵀ J⁻¹ V vanish. For target rank two, rank W is at most one. The computation distinguishes W=0 from every possible nonzero line in its column image. In the latter case write W=uβᵀ. After eliminating the two coordinates of the hyperbolic block, target rank two says that the lower symmetric form vanishes on ker βᵀ. Equivalently it is βλᵀ+λβᵀ for some λ, with either overall sign absorbed into λ. Each position with βᵢ≠0 determines λᵢ by its diagonal, and its pairing with every zero position determines the other λ entries. Every retained tuple is checked directly against the original twelve-column matrix, a factorization LLᵀ, and both the positive-mark cap and all six compulsory quadrangles.

## Enumeration and section geometry

The 32 previous inputs were resolved at 6dc3899f5f50269d901e20fd33aa70843adc1aff (four), 3a9b3fc970dee41f286dc90d48f6aa4269fc5e9a (twenty), and 533eeab256d651e4e0595665bf8d884fefde6714 (eight). In the final 32 inputs, all 46,528 physical cores allow zero pivots inside K. A potential pivot and its secants to every currently known mark must avoid all compulsory ordinary points of the double quadrangles and all the other maximum-to-mark secants.

| Last 32 inputs | Augmented signed cores | Internal pivots | Surviving external partner graphs |
|---|---:|---:|---:|
| Layout 0, all eight signs, and layout 6, masks 0,1,6,7 | 45,568 | 0 | 0 |
| Layout 1, masks 0,3,5,6, and layout 2, all eight signs | 576 | 0 | 160 |
| Layout 11, all eight signs | 384 | 0 | 232 |

For the 45,568 cores, all three negative rays lie outside the original sixteen marks. With an external pivot the 19 positive marks of K are therefore completely determined, and all four residual mixed slots have weight three. Each such heavy needs at least four different nonmaximum partners in K, while the three weight-two marks supply at most two incidences apiece and the lights supply none. At least five of the six distinct heavy/heavy pairs must consequently be partners. Two disjoint pairs already occupy the two zero-light double planes. These pairs cannot occur in another host. Only four eligible heavy/heavy pairs remain.

The remaining section and heavy-partner checks apply the previously derived 364 hyperplane counts of K. The 576 and 384 augmented cores respectively yield 61,472 and 23,360 geometric K sections. The counts reduce these to 27,616 and 3,112. Maximum secants, eligible partner capacities, and hyperplane budgets leave 160 and 232 graphs. Every other signed layout has been excluded at this stage. The five surviving source masks are (1,3), (1,5), (11,3), (11,5), (11,6). All 392 stated invertible maps preserve the 19 physical rays with their four weights, all six quadrangles, all required partners, and every required matching mark.

The complete mixed-coordinate scan, result, and 34 remaining affine boards are in `mixed-rank-six.mjs` and `mixed-rank-six-sections.json` at 81a51d30cc50e5868f96f0baa1b0833569dd0a5b. Run `node mixed-rank-six.mjs standard-ten.txt rebuilt.json`. The affine boards in `matching.classes` specify V (19 projective point labels), B (six blocks of label indices), sat (the indices requiring all eighteen exterior partners), and E (additional pairs requiring a common plane). The coordinate checks and the section counts here are necessary conditions for a complete plane system.
