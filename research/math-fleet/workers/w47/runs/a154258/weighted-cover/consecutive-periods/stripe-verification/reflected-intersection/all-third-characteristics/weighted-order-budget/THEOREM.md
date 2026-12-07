# A weighted obstruction for arbitrary lists of exceptional prime characteristics

Let d(p)=T(p)/gcd(T(p),6) for the Fibonacci state period. Work on either input parity, with the usual finite regular background and one forbidden residue at every characteristic. For each prime P in a finite additional list choose an odd prime power H=q^e dividing d(P), with either q=3, H≥27, or q=5, H≥25. Count the residual arbitrary characteristic Q separately. No coprimality or independence among the d(P) is assumed.

Assign the following upper bound a(P) to the absolute conditional fraction deleted in the q-primary coordinate:

* At q=3, use a(P)=min(1/27,2/H).
* At q=5, use a(P)=min(1/25,2/H).

**Theorem.** If (9/2)·Σ_(q=3) a(P) + 5·Σ_(q=5) a(P) ≤ 1/2, the chosen list, the finite regular background, and any one further odd characteristic Q leave an admissible shift uncovered. All designated forbidden residues are arbitrary. A prime with both kinds of divisors may be assigned whichever single divisor gives the smaller charge. Repetition only duplicates a row and can be removed.

In particular no three-exception cover contains two exceptional characteristics whose normalized orders are divisible by 25 or 27, in any combination. Nor can three characteristics of normalized periods divisible by 27 together with any fourth row cover. Six normalized periods all divisible by 125 with an arbitrary seventh row are also excluded, since 6·5·2/125<1/2. The latter two assertions allow arbitrarily coupled binary and odd-primary coordinates.

## Raw one-primary capacities

Fix the phase and every complementary coordinate before varying the q-primary pair. Partition an order-H orbit into cosets of order 27 or 25 respectively. The two trace functions have the forms A u+B/u and C v+D/v. If either trace is injective on its primitive coset, at most Q₀ of its Q₀² pairs can meet a forbidden value, where Q₀ is the chosen smaller order. When both center, the complete cyclotomic trace census for Q₀=27 or 25 in THREE-EXCEPTION-HEAVY-ROWS.md gives respective absolute maxima 20 or 18. Both are below Q₀. Thus 1/Q₀ always bounds the raw projection loss. Independently the ordinary quadratic has at most two solutions at each fixed other index, yielding 2/H. These slice caps are uniform in the complementary coordinates, including all coordinates at arbitrary other odd primes. If a designated P is itself regular it has already been removed by the regular background.

The regular primary survivors have absolute measures S₃>2/9 and S₅>1/5 on every eligible phase. In a fixed phase, conditional on the full dyadic coordinate, take the product of the normalized regular primary survivor measures. The deletion probability of P is at most a(P)/S_q by conditioning on all complementary coordinates. The law weights phases according to surviving dyadic mass; those slice estimates remain valid after averaging.

## A single arbitrary remaining characteristic

Suppose Q has a prime divisor q≥11 in its normalized order. The regular lower bounds in TWO-EXCEPTIONS-SMALL-SUPPORT.md give S_q>4/q for q=11,13,17,19. For q≥23, the uniform S_q>0.18 also exceeds 4/q. The ordinary raw bound 2/q gives hit probability strictly below 1/2. If 7 divides d(Q), every nonregular characteristic has maximal absolute seven-fiber count at most 8/49 by the complete characteristic calculation in THREE-EXCEPTION-SEVEN.md, and S₇>0.399 gives 8/(49 S₇)<1/2. These arguments work directly for one row and place no support restriction on the other characteristics.

It remains to consider Q supported on 2,3,5. The seven-row price classification in THREE-EXCEPTION-HEAVY-ROWS.md bounds every nonregular row outside 41,107,181,541,2161,2521,103681 by less than 1/3. The stock upper numerators for 2161,2521 and 103681 are each strictly below 1/2 on both parities, in the scale 2^60. For 181 and 541 the true period is 90. There is no varying binary component in the 12-step phase, and their mixed ternary/quinary first-digit mask is an exact 9×25 incidence matrix for every phase and forbidden residue.

The ternary individual digit probabilities are at most 1/(9 S₃)<1/2. The corresponding quinary digit cap is at most 1/(25 S₅)<1/5. By maximizing a bilinear function on two products of these finite probability polytopes, relax the bounds to 1/2 on nine components and 1/5 on 25 components. The vertices have precisely two coordinates of mass 1/2 and five of mass 1/5. For each row pair in the ternary grid it suffices to select the five highest quinary incidence counts. Direct recurrence table enumeration gives these maxima in units of 1/10:

| Characteristic | Even parity | Odd parity |
| --- | ---: | ---: |
| 181 | 5 | 4 |
| 541 | 4 | 3 |

Thus Q other than 41 or 107 has hit probability at most 1/2 across the full surviving law. The sum of the charges of the other list members is strictly below 1/2 whenever that list is nonempty: actual denominators S₃,S₅ strictly exceed 2/9,1/5. The weighted hypothesis therefore leaves positive surviving probability. For the empty list the conclusion already follows from the one-exception bound.

## The final rows 41 or 107

For any fixed residue at 41, at most eight of 64 equal phase/binary labels have quinary first-digit hit count greater than two. For 107, at most eight labels have ternary first-digit hit count greater than one. Both bounds are obtained by exact recurrence on the original 2×2 low binary grid. Global binary survival exceeds 0.149 on each parity, so the good labels have positive final binary mass even after subtracting the whole 8/64. Fix a good label with positive mass and include Q in the restricted regular product law.

For Q=41, quinary survivor mass is now at least S₅−2/25>3/25>1/10. Its reciprocal increases the coefficient to strictly less than 10, twice the coefficient 5 in the hypothesis. Ternary mass exceeds 2/9 as before. For Q=107, ternary survivor mass is at least S₃−1/9>1/9, so its reciprocal is strictly below 9, twice the coefficient 9/2. Quinary mass still exceeds 1/5. No other primary restriction changes in either case. By the same conditioning argument each list member respects its raw slice budget even if it depends on Q's affected coordinate. The union of all remaining deletions has probability strictly less than 1. Periodicity lifts a surviving tuple to positive indices s,t>1.

## Arbitrary odd primary divisors

The same proof permits assigning rows to other q≥7. Use any verified raw conditional bound a(P) at the designated odd coordinate and a uniform regular-survival lower bound s_q≤S_q, adding a(P)/s_q to the budget. Such a coordinate is unaffected by the safe conditioning at 41 or 107. For example, for any prime q≥11 and j≥1, a row with q^j|d(P) costs strictly less than 1/(2q^(j−1)), using a(P)≤2/q^j, s_q=4/q. Therefore even q^(j−1) such distinct characteristics plus an arbitrary one further characteristic cannot cover the admissible shifts. The argument covers arbitrary finite lists and does not assume that any of their other normalized order factors is small.


## Dyadic alternative and explicit two-prime localization

The budget can also assign a row P to the binary coordinate if 2^a divides d(P), a≥3. Give it the weight 128/2^a. On a fixed even-index phase and coarse binary label i,l modulo 2, the binary component of the ordinary term's Binet parameter has order at least 2^(a−2) under i→i+2. Indeed v₂(T(P))≥a+1 and the increment in the ordinary Fibonacci index is 24. With all odd components fixed, at most two ordinary values of that parameter meet a fixed shift residue. Therefore every such binary fiber has raw deletion at most 8/2^a. This argument applies on each individual coarse label and so allows the distributions of odd coordinates used in a special row to depend on that label.

The total binary survivor mass after restricting the labels for 41 or for 107 separately exceeds 1/32. The eight-label cardinality estimate alone is insufficient for this last strict numerical threshold. Instead, at each of 483 low signatures subtract the capacity of those labels after the specific restrictions modulo 3,7,23. For 41 the minimum retained masses in units of 2^−60 are 45550973412388099 and 45781321098407171. For 107 they are 81579770431352067 and 45781321098407171. These are uniform for either assigned residue, and the unconditioned global mass is above 1/8. Sum the binary deletion bound on the 64 equal raw labels, conditioning on the other coordinates before integrating within each retained label. The normalized cost is strictly below (8/2^a)·32 = 2·(128/2^a) for the special choices Q, and below (8/2^a)·8 < 128/2^a for the unconstrained law. This establishes the stated optional weight in the same half-budget.

In a three-exception cover all three normalized periods are supported on 2,3,5 by THREE-EXCEPTION-SEVEN.md. Any row whose period does not divide 2^8·3²·5=11520 has an available weight at most 1/4: use the dyadic guarantee at a≥9, the ternary weight 1/6 at 27|d, or the quinary weight 1/5 at 25|d. Two such rows would violate the half-budget theorem, independently of the third. Thus at least two of the three exceptional characteristics must have normalized periods dividing 11520. These two primes divide gcd(F_(6·11520),F_(6·11520+1)−1). One of the three is also in the independent explicit seven-characteristic heavy list. The conclusion identifies a finite set of possible pairs without asserting that any member forms part of an actual cover.

Run `node verify.mjs` to check the exact phase matrices, integer upper price comparisons, and the 41/107 counts. The proof also uses the externally archived certified quinary and ternary lower bounds, the seven-primary classification, the primitive trace spectra, and the one-row bounds specified above. This is an obstruction to finite modular coverings and guarantees infinitely many actual represented integers in progressions with the stated restricted characteristic lists. Pointwise existence for every individual input remains open.
