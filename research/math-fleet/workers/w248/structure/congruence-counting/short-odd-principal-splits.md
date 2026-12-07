# Mixed terminal comparison at all odd levels with a principal relation through length 55

At each odd level n ≥ 1341 admitting a nontrivial projective principal relation of length at most 55, let T and P be the sizes of the last and preceding spheres in the original signed graph. If at least one terminal sign is unpaired and T ≤ 307, then P ≥ T. There are exactly 226 such odd levels. Their projective principal systoles are 52 at 222 levels, 54 at one level, and 55 at three levels. The conclusion is independent of the distance between opposite splits.

The full projective principal census through length 58 supplies the complete list. For each level the new certificate includes an explicit Euclidean word for a pure translation residue with at least one rotation. Its two central signs have the same mixed cost a. If b is the smaller unsigned residue and b≥a, then appending the appropriate number of shears gives both signs of the translation of exponent k0=ceil((a+b)/2) at cost at most k0. Continuing with pure shears rules out a split at every exponent from k0 through the cyclic midpoint. The verifier multiplies the word in the actual modular group. The 226 cutoffs are at most 56. The volume bound for the signed ball of radius k+2 removes low exponents; 2,588 possibilities remain.

For every candidate, apply the exact meet-in-the-middle translation-circle calculation. At cap L the calculation records the least mixed distance whenever it is at most L, and has a certified lower bound L+1 otherwise. Compare the two physical signed translation lengths min(e,m) and min(e+2,m) with the only possible split diameters k+1 and k+2. The existing signed-circle population lemma counts guaranteed terminal and penultimate elements including their left and right rotated copies. If one of its recorded lower bounds for the terminal sphere, penultimate sphere or last two spheres together is t, p or u, respectively, then T≤max(t−1,p,floor(u/2)) is incompatible with a failing last step. This implication also covers the possibility that the upper bound lies below the terminal count.

| Mixed cap | Mixed word excludes split | Diameter excludes split | Population suffices | Continue |
| ---: | ---: | ---: | ---: | ---: |
| 50 | 166 | 2,240 | 99 | 83 |
| 52 | 52 | 21 | 8 | 2 |
| 54 | 1 | 1 | 0 | 0 |

Across every surviving diameter option in the population rows the displayed maximum is at least 307. The least value in this certificate occurs at n=1695, k=50; no optimality assertion about the actual sphere sizes is required. The last two exponent candidates are decided at n=2115 by a mixed spelling of cost 53, and at n=2139 by an actual signed diameter obstruction above the only candidate 53.

Consequently in any putative mixed failure of size at most 307 at odd n≥1341, the principal systole is at least 56. A folded right component would then need at least 84 projective right positions. This improves the earlier 78-position floor in the mixed comparison, without computing the complete Cayley graph at the exceptional levels.

Run `node verify-short-odd-principal-splits.cjs` for the word, coverage, and population checks. Append `--replay` to recompute the integral word census of each stage.
