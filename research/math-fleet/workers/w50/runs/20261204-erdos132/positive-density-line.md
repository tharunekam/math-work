# Any positive-density line forces linearly many rare distances

Fix α>0. There exist c(α)>0 and n₀(α) for which any n-point planar set A with at least αn collinear points and n≥n₀(α) has at least c(α)n positive lengths of unordered multiplicity at most n. Equivalently, no sequence with a positive-density line can have R(A)/n tend to zero. The argument uses the standard two-degrees-of-freedom planar incidence bound and the Plünnecke–Ruzsa inequality. It gives no numerical value for c(α).

## Hyperbola overlap

For finite real T,U with |T|≥βn, assume |U+T|≤Kn. If c≠0, a,b are any reals, the number N of ordered pairs (u,v)∈U² satisfying

    (u−a)²−(v−b)²=c

is O_{β,K}(n^(2/3)). To see this, translate the entire hyperbola by each of the |T|² vectors (s,t)∈T². All translates are distinct. Two different translates meet in at most two points: subtract their equations to get a genuine affine line, and the nondegenerate hyperbola contains no affine line. Similarly at most two translates in the family contain two prescribed distinct points: the translating parameters satisfy two translated hyperbola equations, whose difference is a nonconstant affine linear equation. Splitting each hyperbola into its two branches, if required, preserves these degree-of-freedom bounds. The Pach–Sharir point-curve incidence theorem therefore applies to these curves and (U+T)². It bounds incidences by O((Kn)^(4/3)|T|^(4/3)+(Kn)²+|T|²). Each original solution contributes an incidence on each translated curve. For a fixed curve the translated solutions are distinct, and different translates are different curves. Thus N|T|² is at most this incidence bound, proving the assertion after division. Constants are independent of the three coefficients a,b,c; only c≠0 matters.

Reference: J. Pach and M. Sharir, *On the number of incidences between points and curves*, Combinatorics, Probability and Computing 7 (1998), 121–127, https://doi.org/10.1017/S0963548397003192 . Its two-degrees-of-freedom bound for P points and C bounded-degree curves is O(P^(2/3)C^(2/3)+P+C), under the stated uniform multiplicity hypotheses.

## Boundedly many parallel rows

Suppose for contradiction there is a sequence with n→∞ and R(A)=o(n). Write J for the number of all positive lengths. Since frequent lengths use at least n+1 unordered pairs each, J≤n/2+R≤n for large n. Rotate so an αn-point line is horizontal. The populated lines parallel to it will be called rows. Let S be the abscissae on the base row and take its ordinate as zero. Then |S−S|≤2J+1≤2n+1, as the nonzero signed differences are signed realized lengths. Applying Plünnecke–Ruzsa with base −S and increment S gives |S+S|≤((2n+1)/|S|)²|S|=O_α(n).

From a point (a,h) on any row, at least |S|/2−1 distinct positive distances are realized to the base row. If two such points lie at different absolute heights, h²≠h'², any common distance gives a solution (u,v)∈S² to (u−a)²−(v−a')²=h'²−h². The hyperbola bound with U=T=S gives only O_α(n^(2/3)) common lengths. Select L=ceil(3/α) anchors at distinct absolute heights, if available. Their union would have at least L(|S|/2−1)−O_α(n^(2/3))>n lengths for all sufficiently large n, contradicting J≤n. Thus fewer than L absolute heights occur. There are at most 2L populated rows, counting both signs.

## Distinct vertical gaps have negligible overlap

Pass to a subsequence on which the number r of populated rows is fixed and the proportions of points on each row, indexed in increasing order of height, converge. A heavy row has strictly positive limiting proportion. The other rows together have l=o(n) points. The actual heights and the sets of abscissae may vary with each configuration.

Let T now contain all abscissae on all rows. Then n/r≤|T|≤n. Put D=T−T. For a fixed ordered pair of rows whose absolute separation is v, each positive realized length determines at most two horizontal differences: their squares both equal the squared length minus v². A zero horizontal difference contributes at most one additional value. Summing over r² ordered row pairs gives |D|≤r²(2J+1)=O_r(n). Apply Plünnecke–Ruzsa with base −T and increment T to get |D+T|=|2T−T|≤(|D|/|T|)³|T|=O_r(n). The use here is Theorem 3.7 in B. Green's Oxford notes, https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf .

For two distinct nonnegative vertical gaps v,v', any common positive length has corresponding horizontal differences u,w∈D satisfying u²−w²=(v')²−v²≠0. Use the hyperbola bound with U=D and this T. There are O_r(n^(2/3)) common lengths per gap pair, and at most r² possible row gaps. It follows that, for any specific vertical gap chosen in a configuration, at most O_r(n^(2/3)) lengths at that gap also arise at a different gap.

## Almost periods on the real line

For any nonempty finite X⊂ℝ, write p(u)=|X\(X+u)|=(1/2)|(X+u)△X| and P_k={u: p(u)≤k}. If k=o(|X|), then |P_k|=O(k+1). For k=0, a nonzero translation cannot preserve a nonempty finite set of reals. For k≥1 put s=floor(|X|/(2k)), assuming |X|≥4k. By the symmetric-difference triangle inequality, p(u+v)≤p(u)+p(v). Therefore sP_k⊆P_{sk}, where sP_k is the s-fold sumset. A member of P_{sk} has at least |X|/2 representations as a difference of two elements of X, so |P_{sk}|≤2|X|. For finite nonempty sets of reals |Y+Z|≥|Y|+|Z|−1 by ordering; hence |sP_k|≥s(|P_k|−1)+1. Combining and using s≥|X|/(4k) proves |P_k|≤1+8k.

## A vertical gap supplying many rare lengths

If only one row is heavy, it contains n−o(n) points. Pinning at its leftmost point gives at least n−o(n) distinct lengths; then R≥J−n/2 contradicts R=o(n).

Otherwise take the lowest and highest **heavy** rows, with abscissae X,Y of cardinalities x,y both Ω(n) on the selected subsequence. Their positive separation t is the largest possible gap between heavy rows. Among heavy rows only this pair can attain t. Pinning a vertex of either row against the other produces Ω(n) distinct lengths at this gap. Discard all lengths also realized at a different gap, losing O_r(n^(2/3)), and discard the single possible length with zero horizontal offset.

For any remaining length its horizontal offsets at gap t have the form ±u, with u>0 uniquely determined by the length. The number of heavy-heavy pairs is

    E_u = |X∩(Y+u)| + |X∩(Y−u)|.

Every pair involving a light point can only occur at this same gap. A fixed light endpoint has at most two possible choices of partner row, at ordinate displaced by +t or −t. On either row there are at most two possible abscissae, displaced by +u or −u. Thus all unordered pairs with at least one light endpoint contribute at most 4l, including light-light pairs. Counting some light-light pairs twice here is an upper bound.

A frequent length therefore has E_u>n−4l. If this inequality holds, then

    |X△(Y+u)| + |X△(Y−u)| = 2(x+y−E_u) ≤ 8l,

because x+y≤n. Since |(Y+u)△(X+2u)|=|(Y−u)△X|, the triangle inequality gives |X△(X+2u)|≤8l, i.e. 2u∈P_{4l} for X. The almost-period bound gives O(l+1) possible offsets. Distinct remaining lengths have distinct positive u. Removing those O(l+1) frequent candidates leaves Ω(n) rare lengths on the subsequence. This contradicts R=o(n).

The proof is a conventional argument. Neither the incidence theorem nor the resulting positive-density-line theorem is claimed formally verified in Lean here. The positive-density-circle theorem is documented separately.
