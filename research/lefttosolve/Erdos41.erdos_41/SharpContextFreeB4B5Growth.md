# Sharp context-free digit growth at orders four and five

Fix a base k≥2 and count canonical numerals of length at most J in a fixed context-free language. For ordinary B_h rows, where equal h-term sums must have identical multisets even with repetitions, the largest possible growth exponents are

| Order h | Sharp cumulative growth exponent |
|---|---|
| 2 | 3 |
| 3 or 4 | 2 |
| 5 or larger | 1 |

CubicContextFreeSidonRow.md and ContextFreeDigitBounds.md establish the h=2 endpoint. SharpContextFreeB3Growth.md proves the quadratic upper bound at h=3 and the bounded-language rank reduction used below. Every B₄ row is B₃ by padding. This note proves a matching quadratic B₄ lower bound and a linear upper bound already at h=5.

## A five-point switch for any four rational directions in the plane

Here a direction means a one-dimensional space of linear forms. For four distinct rational directions choose rational linear coordinates X,Y so the forms, independently rescaled and reordered, are X, Y, X+Y and X+tY, with t<0. Start with the first two as coordinates, rescale them to give the third as X+Y, and the fourth has t outside {0,1}. For positive t<1 swap X,Y to invert t. For t>1 use coordinates X'=X+Y and Y'=-Y, making the new coefficient 1−t. Each change is rational and invertible.

Number indices from 0 to 4. Define

    X = (0, t−t², −t², −t, t−2t²)
    Y = (0, (t−1)², 1, t²−t+1, t²)
    q = (1,0,4,2,3)
    A_i = (X_i,Y_i),   B_i = (X_i,Y_{q_i}).

The following table gives, for each direction, indices p_i with equal projections on A_i and B_{p_i}. These are polynomial identities in t, as verified directly by substitution or by the coefficient checker.

| Form | Matching permutation p |
|---|---|
| X | 0,1,2,3,4 |
| Y | 1,0,3,4,2 |
| X+Y | 2,3,4,0,1 |
| X+tY | 3,4,1,2,0 |

The origin A_0 is absent from the B side. For t<0 each X_i with i>0 is nonzero, and Y_{q_0}=(t−1)²>0. Each collection has five members counting multiplicity. Cancel common members, pull both sides back by the rational change of coordinates, and clear denominators. This supplies a nontrivial integral switch of size at most five in all four projections. With fewer than four directions extend the family to four rational lines before applying the construction.

In SharpContextFreeB3Growth.md, each stratified linear component has a finite active set of rationally weighted suffix exponents v and numerical parameterization f(z)=Σ_v c_v k^{v·z}. Suppose their rank is at least two. Restrict shifts to two independent parameter coordinates. Each of these periods has at most two nonzero block contributions, giving at most four distinct nonzero cumulative projected directions. The switch just proved gives two different multisets of shifts with identical projections for every active exponent. Consequently the two corresponding sums of numeral values agree for every sufficiently positive parameter z. To ensure the sums represent different multisets of actual sites, choose positive integral D separating the dot products with all distinct full active exponent vectors. For any unequal shifts, full rank of the two projected coordinates gives a nonzero coefficient in the difference of f(tD+shift) values. Its leading exponential is nonzero for all sufficiently large t. Thus on the finite support of the switch these values are pairwise distinct simultaneously. Pad the resulting equality to order five with copies of any site. This contradicts B₅.

Every component therefore has active rank at most one. Each active suffix length is bounded by the word length, so a single integer in [0,J] determines the value in the component. Finitely many components give O_L(J+1) up to length J. Higher B_h inherit the bound. For each h the regular language of powers k^{mn}, with k^m>h, is B_h and has Θ(J) growth.

## A quadratic context-free B₄ language

Use macro-base K≥5⁴ and tags d_j=5^(j−1), 1≤j≤4. For all nonnegative u,v take the words

    d4 0^(3u) d3 0^v d2 0^v d1 0^u.

The grammar is S→d4 A, A→000 A 0 | d3 B d1, B→0 B 0 | d2. The macro-length is 4+4u+2v, and the nonzero markers recover u,v. For every requested base k take K=k^q≥5⁴ and use q-digit blocks, unpadding the fixed leading marker. This gives canonical words and preserves Θ(J²) growth. In a sum of four word values the macro-digits are at most 4Σd_j=5⁴−1. The base-five digits of each such macro-digit count all four tags independently, so the sum determines the multiset of projections for each tag. Their linear forms from least to most significant, after dropping the constant offsets 0,1,2,3, are u, u+v, u+2v, 4u+2v. In coordinates X=u and Y=u+v, these become X, Y, −X+2Y and 2(X+Y). We show that these four directions uniquely recover every unordered multiset of four parameter points.

Suppose that the two projection-equivalent multisets differ. Remove common points on opposite sides counting multiplicity, leaving r≤4 points on either side, with no point shared across sides. Choose any perfect matching for each direction. For a fixed left point, matching it to the same right point in two different directions would make them coincide since every pair of directions is independent. Its four targets are therefore distinct, hence r=4. This argument allows internal repeated points on either side.

Write the left points as (x_i,y_i), 0≤i≤3, and number the right points using the identity X matching. Let p,q,s be the successive matchings for Y, −X+2Y, X+Y. Then the right points are (x_j,y_{p⁻¹(j)}). At each index the four entries i,p_i,q_i,s_i must all differ. Subtract a common translation to put x_0=y_0=0. For either of the last two forms (a,b) and its matching r, the equations are

    a(x_i−x_{r_i}) + b(y_i−y_{p⁻¹(r_i)}) = 0.

Take rows i=0,1,2 of (a,b)=(−1,2), then rows i=0,1,2 of (1,1). Use column order x₁,x₂,x₃,y₁,y₂,y₃. Simultaneous conjugation by one index permutation preserves the matching problem. There are exactly 24 ordered triples of permutations satisfying the distinctness condition, in four conjugacy classes. The determinants of the six displayed rows on these classes are

| p | q | s | Class size | Determinant at representative |
|---|---|---|---|---|
| 1032 | 2301 | 3210 | 6 | −24 |
| 1032 | 2310 | 3201 | 6 | −3 |
| 1230 | 2301 | 3012 | 6 | −32 |
| 1230 | 3012 | 2301 | 6 | −25 |

Here 1032 denotes the permutation sending indices 0,1,2,3 to 1,0,3,2. The enumeration can be reproduced by choosing p,q,s in order from the 24 permutations, testing their four entries at each index, and taking the lexicographically least simultaneous conjugate as representative. The companion script exhausts that finite enumeration and computes every determinant using integer arithmetic. Each representative forces all six unknowns to vanish. All points then coincide, contradicting the disjointness of the two sides. This proves the B₄ assertion with repeated elements allowed.

These conclusions concern the class of rows with a fixed context-free digit language. The class assumption is absent from the unrestricted Erdős problem.
