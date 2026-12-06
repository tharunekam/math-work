# Sharp signed expansion of the equal-diagonal and trace-zero bulk

Let n≥3 be odd. In G=SL₂(ℤ/n), write a,b,c,d for the four matrix entries. For any X contained in the locus where a=d or a=−d, a≠0 and c≠0, its closed neighborhood under left and right multiplication by T,T⁻¹ has size at least (3−2/(n−1))|X|. The locus contains every all-four-entries-nonzero matrix with equal diagonals or trace zero. The coefficient is sharp for the translation moves on this full stated locus, even inside a single unit c sheet.

For the original terminal sphere of size f, if b of its members belong to the stated locus, (n−1)(g_(D−1)+f)≥(3n−5)b. Thus a proportion at least 2(n−1)/(3n−5) suffices for the true terminal step to descend. Full support there gives (2n−4)f≤(n−1)g_(D−1).

## Unit lower-left coordinate

All four translations preserve c. If c is a unit, a and d freely determine b=(ad−1)/c. Set s=(a+d)/c and t=(a−d)/c. This gives a bijection of the sheet with (ℤ/n)², since 2 and c are units. Left translation shifts a by ±c and right translation shifts d by ±c. The corresponding four shifts in (s,t) are all (±1,±1). The indicated sources are the two coordinate axes with their common origin removed.

Give every source one unit of weight at itself. For vertical-axis sources use the target rows s=±1, omit t=0, and give the targets t=±1 half capacity on each row because the other axis can reach those four crossing targets. Each remaining position has unit capacity. In a fixed row, the bipartite graph between source labels t and target labels t±1 is a 2n-cycle, since moving twice adds two and n is odd. Deleting the source and target zero divides it into two paths with k=(n−1)/2 sources and k targets apiece.

Explicitly on the path of sign σ=±1, source i (0≤i<k) has label σ(2i+2). In units of 1/(2k), send k+i to target σ(2i+1) and k−1−i to target σ(2i+3). The terminal amount to the deleted zero label is zero. Every source sends 2k−1. The initial target σ receives k and all interior targets receive (k−i)+(k+i)=2k. Use this on both rows, and transpose for horizontal-axis sources. Crossing targets receive two half allocations. The combined supply at each point is 1+2(1−1/(2k))=3−2/(n−1). Every weight uses an actual marked translation and every target receives at most one. On the full 2n−2 source points the closed translation neighborhood has exactly 6n−10 members, giving equality.

## Nonunit lower-left coordinate

For c≠0 a nonunit, put g=gcd(c,n)>1. On a fixed first column (a,c), the determinant equation gives ad=1 modulo g. The choices d=a and d=−a would imply a²=1 and −a²=1 modulo g, simultaneously impossible since g is odd and exceeds one. Thus all eligible sources on the column have the same d. Their three right translates by I,T,T⁻¹ have d-coordinates d,d+c,d−c, pairwise distinct since c and 2c are nonzero. They give the stronger coefficient three. Targets on different c sheets are disjoint.

## Shifted crosses on arbitrary arithmetic sheets

For any c≠0, let g=gcd(c,n) and m=n/g. Fix a,d modulo g and choose reference lifts a₀,d₀. Then x=((a−a₀)/g)(c/g)⁻¹ and y=((d−d₀)/g)(c/g)⁻¹ are well defined modulo m; left and right translation shift them separately by one. For any chosen s₀,t₀, the same construction on x+y=s₀ or x−y=t₀, with their intersection removed, yields coefficient 3−2/(m−1) for every physical subset projecting to that cross. Each marked step is bijective, so its residue allocation lifts through arbitrary b multiplicities. The constants s₀,t₀ may be chosen independently on each disjoint (c,a mod g,d mod g) sheet. This includes generic matrices with four nonzero entries and a≠±d. Always m≥3 here, so each coefficient is at least two.

## Symmetry of the remaining four-nonzero part

Each matrix with four nonzero entries is outside the projective pure translation subgroup. Flipping a rotation in a shortest spelling implies both signed lifts have the same length. Conjugation by D=diag(1,−1) preserves word length and sends the matrix to [[a,−b],[−c,d]]. This cannot equal either sign of the original matrix at odd n when all four entries are nonzero. Thus every such point occurs in a four-element orbit under negation and D-conjugation, and the total zero-entry population of a signed rank is congruent to the rank size modulo four.

Inversion also preserves word length. It preserves one of the four-element orbits exactly if a=d or a=−d, by comparison of [[d,−b],[−c,a]] with the four possible matrices; 2 is a unit. The two exceptional conditions are disjoint on the four-nonzero locus. All remaining generic points occur in orbits of size eight. Genuine terminal spheres can have a large generic population, as recorded in the separate full-coordinate census.

Run `node verify-bulk-diagonal-cross.mjs` for the explicit weight and matrix checks. It tests every source sum, target capacity and marked move in all 99 odd grids from 3 to 199, and a shifted grid, and checks the actual coordinate map and nonunit columns in a range of prime and composite examples. The above formulas prove the statement for every odd n.
