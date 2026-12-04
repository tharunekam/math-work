# Quantitative continuity consequence of the equality-face support check

This argument concerns the literal 16-vertex Vega graph and uses the exact QF_LRA infeasibility reported in the accompanying equality-face receipt. It gives a positive rational width near independent mass 2/5 for weights with at least 13 coordinates bounded below. The width is very small. This argument has not been checked in Lean.

Write b(w) for the minimum ordered edge energy of a bounded fractional half of weights w, and alpha(w) for maximum independent-set mass. All weights below are nonnegative and sum to one.

## Continuity

For normalized w,w', clamp an optimal half s for w coordinatewise to min(s,w'). The lost mass is at most half the L1 distance between w and w'. Refill this amount using the residual capacities of w'. The resulting bounded half s' has L1 distance from s at most the L1 distance between w and w'. The identity
`Q(s')-Q(s)=B(s'-s,s')+B(s,s'-s)` and the half-mass bounds yield
`|Q(s')-Q(s)| ≤ ||s'-s||_1`. Exchange the roles of w and w' to obtain the same Lipschitz bound for b.

## A fixed gap if the low-price region has insufficient independent mass

Assume alpha=2/5. Fix a maximizing independent set I. Use the upstream Razborov notation r=1/10, R1 the vertices of I-price greater than 1/5, R0 the remaining outside vertices, r1=1/2−mass(R1)≥r, m0=r+r1, and beta the maximum independent mass inside R0. Suppose beta<r.

In this case b(w)≤1/25−1/1000000. Indeed, if both complementary R0 mixtures exceeded this threshold, their weighted-average identity from the Razborov slack note would give `lambda²<1/40000`, where lambda=(r1−r)/m0. Hence m0=2r/(1−lambda)<40/199. The two mixture inequalities and the total-degree bound imply
`d0 < 2 alpha m0−4(1/25−1/1000000) < 32/199−4(1/25−1/1000000) < 1/650`,
where d0 is ordered R0 energy. Since m0<40/199 and I has mass 2/5, R1 has positive mass, so R0 uses at most fourteen vertices. The lighter-endpoint deletion argument gives `d0≥2(m0−beta)²/13>1/650`, a contradiction.

## An explicit gap on a clipped equality face

Fix a rational eta>0 and a set H of 13 vertices. For now assume alpha(w)=2/5 and all coordinates in H are at least eta. Choose an integer q divisible by 10 and by the denominator of eta. Set
`D=q*4^16`, `K=256 D²`, `L=16^(-2^15) K^(-(2^15−1))`, and `g=L²/(4D²)`.

The equality face is the finite union, over a maximizing inclusion-maximal independent set I, of polytopes cut out by normalization, nonnegativity, the equation w(I)=2/5, the 30 independent-mass ceilings, and the thirteen lower bounds in H. Subdivide each such polytope using all hyperplanes d_A(v)=1/5 for every maximal independent A and every vertex v. All coefficient rows have entries in {0,1} up to row sign and Euclidean norm at most 4. Every right side is an integer multiple of 1/q. At a vertex, choose 16 linearly independent active rows (including equalities). Cramer's rule and Hadamard's inequality give a common coordinate denominator at most D. In particular, any strict positive coordinate or strict positive price deficit 1/5−d_A(v) at that vertex is at least 1/D. For the deficit assertion, q is divisible by 5 and all coordinates have denominator dividing q times the determinant of these same active rows.

By Caratheodory's theorem and normalization, w is a convex combination of at most 16 vertices of one such closed cell. List its positive coefficients as lambda_1≥...≥lambda_n>0. Choose the first k with tail mass `T=sum_{j>k} lambda_j ≤ lambda_k²/(16D²)`. Such k exists at n. For each earlier index j, the failed test and `sum_{i>j} lambda_i ≤16 lambda_(j+1)` imply `lambda_(j+1)>lambda_j²/K`. Since lambda_1≥1/16, it follows that lambda_k≥L.

Renormalize the first k coefficients to get w*. It remains in the same closed cell, has alpha=2/5, and keeps all thirteen lower bounds. Its distance from w is at most 2T. If any maximizing base has beta<r, the preceding gap of 1/1000000 already gives `b(w*)≤1/25−lambda_k²/(2D²)` since D≥10·4^16. Otherwise every maximizing base has an eligible independent filler. The support≥13 QF_LRA result implies that some maximizing base A and eligible filler J have a member u of positive weight with d_A(u)<1/5. If no such member existed, w* would satisfy the infeasible linear formula.

All original cell vertices have nonnegative coordinate u and the same weak sign for the price-deficit hyperplane. Each strict positive linear quantity at w* is therefore positive at a retained vertex. Each retained coefficient after renormalization is at least lambda_k. Consequently both `w*_u≥lambda_k/D` and `1/5−d_A(u)≥lambda_k/D`. Proportionally filling the deficit r=1/10 from J gives
`Q ≤ 1/25 − (2r/w*(J)) w*_u (1/5−d_A(u)) ≤ 1/25−lambda_k²/(2D²)`,
because w*(J)≤2/5. The Lipschitz cost to return to w is at most `2T≤lambda_k²/(8D²)`. In both cases `b(w)≤1/25−g`.

## Transfer to the strict domain

For a supplied lower bound rho on thirteen original weights, use eta=rho/2 in the preceding constants. If `2/5−g/4 ≤ alpha(w)<2/5`, choose any vertex v of a maximizing independent set and write
`t=(2/5−alpha(w))/(1−alpha(w))`, `w'=(1−t)w+t delta_v`.
An independent set containing v was maximizing, so alpha(w')=2/5. Since t≤5g/12<1/2, w' keeps thirteen weights at least eta. The equality-face gap applies, and its hypotheses do not require the core or outer-balance conditions. Finally `||w−w'||_1≤2t≤5g/6`, giving `b(w)<1/25`.

The bound does not control weight vectors concentrating on twelve or fewer coordinates as rho tends to zero. The finite SMT exclusion and the imported Razborov slack identity are the proof inputs that would need formal certificates for upstream submission.
