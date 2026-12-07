# Two ranked frequent lengths in a diameter lens

Let A be a finite set in the Euclidean plane and let a,b in A realize the diameter D. Let n=|A|, let s be the number of distinct positive realized lengths, and let R be the number of those occurring on at most n unordered pairs. Define H as the number of distinct d>D/2 occurring on more than n unordered pairs and occurring on at least one spoke from a or b. Then

    n ≤ 4 + 8(R + H + 1)(R + 2)(4R + 3).

One can also replace R+H+1 in this bound by s. This gives a quantitative lower bound on R when s/n is small. For example, since (4R+3)≤4(R+2), the second inequality gives (n−4)/(32s)≤(R+2)² whenever s>0.

## Proof

If n≤2 the stated bounds are immediate. Write K=R+2. When s<K, every noncentral site determines an ordered pair of positive distances to the two diameter sites. At most two sites have any one pair of specified radii. Thus n≤2+2s²≤2+2(R+1)², which is below the stated right-hand side. For the spectrum-only form use s≥1 when there are two different pins.

Suppose s≥K. The K greatest distinct lengths contain two distinct frequent lengths e<f, since at most R lengths in the whole spectrum are rare. Both multiplicities exceed n, so e and f cannot be the diameter, whose unordered multiplicity is at most n. After deleting a,b, at least n−4 edges in the two colors survive. In detail, the join between the two pins has neither color. The n−2 remaining sites contribute at most one spoke each plus one additional spoke at each doubly pinned site. There are four ordered choices of e,f as the two radii, each permitting at most two sites, so at most n+6 edges are removed. There were at least 2n+2 in total.

Let T consist of D/2, all rare lengths, and the H frequent long spokes. Every site is in a radial class indexed by T around a or b. The triangle inequality gives a distance at least D/2 to one of them. Equality gives the first entry of T, and strict inequality gives either a rare value or a frequent long spoke. The same covering property holds with T the entire realized spectrum, since any site different from a has a nonzero distance to a, while a is at nonzero distance from b.

For each center and each radius in T, keep the K most clockwise and the K most counterclockwise sites on that radius, in the angular order of the diametral lens. Write B for the resulting union intersected with A. The pencil endpoint lemma puts both ends of every surviving e- or f-edge in B. The two centers together give |B|≤4K|T|.

Inside B, the upper rank of e is at most R+1, and that of f is at most R. For the latter inequality observe that all values higher than f, together with f itself, are distinct values higher than e in the global spectrum. Restricting the configuration cannot increase either upper rank. The canonical upper-rank theorem bounds the two multiplicities inside B by (4(R+1)+1)|B| and (4R+1)|B|. Hence

    n ≤ 4 + (8R+6)|B| ≤ 4 + 8|T|(R+2)(4R+3).

The two choices of T give the claims.

## Higher threshold

If h of the two chosen squared lengths exceed D²/2, there are at most 8−h² doubly pinned sites, and at least n−4+h² surviving edges. When both lengths exceed the cutoff, the ordered radii to a,b identify at most one site. There are at most four double-pinned sites, at most n+2 edges disappear, and at least n selected edges survive. In this case the estimate from B has no additive 4. The proof uses the doubled four-site Gram determinant. The three exact examples in `notes/two-rank-sharp-counts.md` give equality in the deletion bounds on both sides of the threshold.

## Lean interfaces

The unrestricted calculation uses canonical `pairMultiplicity` and `rareDistances`. The full pinned statement is `PinnedPencils.Linear.two_rank_long_obstruction`; the spectrum-only corollary is `PinnedPencils.Linear.two_rank_spectrum_obstruction`. The canonical upper-rank inequality is `OMA.R_erdos_132_R2.pairMultiplicity_le_of_upper_rank`. These are W50 research results and have no separate H3 submission.

The executable check in `checks/two-rank-support-grid.mjs` exercises all 65,519 subsets with at least two sites of a 4×4 integer grid. Of these, 62,869 have short spectra and 2,650 reach the two-frequent branch. Across all eligible pairs of diameter sites and pairs of frequent top values the code checks 4,472 selections, including their ranked supporting endpoints. The separate algebraic examples exercise the high-radius branch.
