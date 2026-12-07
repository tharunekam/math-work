# Four counts at one Fibonacci covering residue

For a full triple mask, fix a covering prime, its residue r, and two opposite squared-index phases j and k. Count the matches from each of the ordinary Fibonacci phases 2 and 4 in each squared-index phase at r. The stored vectors are [A_j,B_j,A_k,B_k,r]. Each retained vector is attained, and every vector at every r lies coordinatewise below a retained vector.

At p=185641 and (j,k)=(0,3), the previous exact separate frontiers allow B_0+B_3 up to 84. The exact four-count bound is 64 at residue 105536. For the weighted sum 3B_0+A_3+3B_3 they allow 268. The actual maximum is 202, attained at the same residue by (4,28,10,36).

The comparator uses the earlier exact ordinary-side frontiers in each phase together with the earlier exact frontier of the two combined counts for the pair of phases. For each undominated combined pair (s,t), cap the first phase total by s and the second by t. Maximize a nonnegative weighted sum in each phase by filling the larger weight first, subject to a permitted separate two-side frontier pair and its total cap. Maximize again over all stored (s,t). This computes the optimum in the earlier relaxation. The four-coordinate table retains the requirement that all four counts come from the same r.

For seven primes and the three opposite-phase pairs there are 1,453 undominated vectors. Among the 225 primitive nonnegative integer directions with entries at most 3, the full vectors improve 3,885 of 4,725 comparisons. These are local bounds for free mask 7. For non-full masks the two ordinary counts within a phase must use the same fixed complement class.

The recurrence-based all-six-phase computation and the fast-doubling half-period computation agree on both ordinary counts at every residue of each phase before the frontier is extracted. The verifier checks each vector's actual witness, all pairwise maximality inequalities, and domination for every residue separately. Run `node replay-full-mask-four-counts.js` in this directory. The matching census across complete six-coordinate configurations is a separate calculation.
