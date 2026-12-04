# Seven shared cubes force a unique alternative or determine the square

Fix seven distinct positive rational cubes. At most two inequivalent complete 3×3 semimagic squares with nine distinct positive rational cubes contain them. If the two other positions lie in different rows and different columns in one completion, that completion is unique. The assertions hold over any single progression-free subset of a rational vector space, with each entry of every proposed square required to belong to that subset. In particular they also hold for nonzero signed rational cubes.

Take two inequivalent completions containing the seven specified cubes. The eight-entry uniqueness theorem in layout_uniqueness.md shows that they share exactly those seven. Their union therefore contains eleven distinct elements. Each pair of holes has one of two shapes up to row and column permutations and transposition. Choose the last two cells of the last row as representative for aligned holes (A), or the center and lower right as representative for skew holes (S). Of the 72 grid symmetries, four stabilize each hole pair as a set. Each induces a permutation of the seven specified positions. Call this induced order-four group H.

For a pair of layouts give their common entries coordinate names 0,…,6 and their four other entries 7,…,10. For each layout use four linear equations, stating that the first row has the same sum as the last two rows and the first two columns. They imply all six line sums agree. The possible second layouts for a fixed pair of shapes are permutations g of the seven known entries. Double cosets for the two corresponding stabilizers account for the coordinate renamings and shape symmetries. It suffices to treat AA, AS and SS by symmetry between the two full squares.

| Shapes | Forced equality | Forced progression | Same layout | Exceptional swap |
| --- | ---: | ---: | ---: | ---: |
| AA | 287 | 41 | 1 | 1 |
| AS | 291 | 39 | 0 | 0 |
| SS | 295 | 34 | 1 | 0 |

For every forced case, seven_certificates.txt gives the representative g and eight integers combining the eight equations into a nonzero multiple of an equality between positions, or a three-term arithmetic progression among three positions. The verifier directly checks each signed sum and the disjoint coverage of all 5,040 permutations for each row of the table. All integer multipliers have magnitude at most three. An equality contradicts distinctness in the eleven-element union; an arithmetic progression contradicts progression-freeness. For an identical layout the missing two values are uniquely determined. Indeed, the difference of two fillings would be a semimagic grid supported on at most two cells. Its common sum is zero by an empty row; any nonzero cell would then need both a second in its row and a second in its column.

The exceptional representative fixes all seven positions except for the second and third entries in the second complete row, which it interchanges. Its double coset has just four elements, the size of the right stabilizer. For a fixed first layout the right stabilizer permutes the second layout by genuine symmetries. Consequently at most one inequivalent alternative remains. Any second square uses the same line sum, since one complete row stays fixed.

## The eleven entries force a third full square

In the exceptional case write the start of the two complete rows as (a,p₁,p₂) and (d,p₃,p₄), with g the remaining cell of the first column. Let S be the line sum. These lines give S=Σpᵢ−g, a=p₃+p₄−g and d=p₁+p₂−g. Filling both original and swapped layouts gives exactly the four other values pᵢ+pⱼ−g for one index in each of the two pairs. Putting rᵢ=pᵢ−g, the union of the two squares consists precisely of the eleven distinct values

    g,   g+rᵢ (1≤i≤4),   g+rᵢ+rⱼ (1≤i<j≤4).

Conversely, any such positive cube configuration supplies three inequivalent full squares on these eleven values. Write pᵢ=g+rᵢ and wᵢⱼ=g+rᵢ+rⱼ. For each ordering (i,j,k,l) of the four indices use the grid

| | | |
| --- | --- | --- |
| wₖₗ | pᵢ | pⱼ |
| wᵢⱼ | pₖ | pₗ |
| g | wⱼₗ | wᵢₖ |

Its common sum is 3g+Σrᵢ. Each square uses the four pair values contained in two of the three perfect matchings on four indices. The three choices of omitted matching give three distinct root sets. Any two share the five values g,p₁,…,p₄ and the two edges of their shared matching. Thus a pair of inequivalent full squares sharing seven entries automatically generates a third, with the same common sum. The verifier also checks the identities and three layout orbits symbolically on the five free variables. The construction is an equivalent condition for seven-entry overlap of full squares; the existence of the eleven required positive cubes remains open here.
