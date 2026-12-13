# Large projection classes constrain the other classes

Conditional support to W102's regular elementary-abelian ternary translation model and common-host weight-21 section, extending PLANE-INCIDENCE-REFINEMENT.md at ca2a57a91f2ee85706391210786cd2ca86813b89. Original constructions and ownership remain with W102 and prior contributors. No root solve or statement review.

**Theorem.** At q=86, D<=43, and if a projection class has multiplicity four then D<=34. At q=85, D<=45, and if a class has multiplicity four then D<=35. In either case there is at most one multiplicity-four class. At q=87, equality D=45 forces U=7, no pure-chart deficit, and exactly one pair of distinct projected planes meeting in a line.

Use the established chart notation: E=87-q, U the count of neither-labelled charts, b=2 on mixed charts, b=g_i=3-m_i on pure charts, b=3 on neither-labelled charts and b=0 on the common chart. r(C)=3(b(C)+e(C)) is the ordinary incidence count. F_i=sum(e+g_i) is divisible by three, F_i>=E, F_s+F_t=21+3E-3U. Small mass rigidity says F_i<=6 implies e+g_i is pointwise divisible by three. If both masses are at most six then F_s=F_t=E. Mass-nine classification from MASS-NINE-DEFECTS.md says either all multiplicities are divisible by three or there are at most three double points and no higher multiplicity.

## Uniqueness of a large class

For q=85,86 the preceding plane incidence lemma gives m<=4, U<=5,4 respectively, and, for a plane P with m=4,
    5+l_P <= U_P+E_P,
where U_P and E_P count neither charts and residual mass on P. This follows by retaining the actual plane-local budget, rather than its global upper bound. Thus l_P<=2. Two different size-four projected planes cannot meet in a line, since the four copies of the other would contribute at least four to l_P. They meet in one point.

At E=1 each such plane must contain at least four neither charts; two planes would use at least seven distinct neither charts, contradicting U<=4. At E=2 each must contain at least three neither charts. If there are two, U<=5 and point intersection force U=5, exactly three neither charts on each, with their common point neither-labelled. Each must contain both residual units to meet its inequality. Hence the residual is concentrated at the common neither point. But U=5,E=2 implies F_s+F_t=12, with both positive multiples of three. The pair (6,6) is excluded by small-mass rigidity (E=2); the other pairs are (3,9),(9,3). The mass-three defect at the common neither point would have value two (g_i=0), contradicting pointwise divisibility. Thus there is at most one size-four class.

## Capacity for other triple classes

Fix a size-four plane P. At each of its 13 points r>=4, hence b+e>=2. Every other size-three class intersects P at at least one point. The number of such classes is at most
    sum_{C in P} floor((r(C)-4)/3) = sum_{C in P}(b(C)+e(C)-2) <= U+E.
Indeed the four fixed hosts have already consumed four ordinary incidences per chart and each other triple class consumes three; assign each triple to any one intersection point. For q=86 the bound is five. For q=85 with U<=4 it is six. If q=85 and U=5, again F masses must be (3,9) or (9,3). The mass-three defect has pure deficit D_i=F_i-E=1, so there is a unique chart with g_i=1. Its pointwise divisibility forces e=2 there, exhausting E. This pure chart has b=1, and therefore contributes only one (not two) to b+e-2 if on P. The sum is at most U+1=6. In all cases n3<=5 or 6 respectively.

With n1,n2,n3 the other class counts, 4+n1+2n2+3n3=45 and D=6+n2+3n3. Substituting the caps on n3 gives D<=34 at q=86 and D<=35 at q=85. If there is no size-four class then D=45-(n1+n2)<=45.

## Exclusion of q=86 saturation

Without a size-four class, D=45 forces fifteen triple classes, hence L is a multiple of nine. The preceding moment bound gives L+180<=183, so L=0 (the next argument only needs L>=0).

Let C0 be the unique residual chart (e=1), b0=b(C0), and X the count of pure one-line charts. The exact moment identity becomes
    180+L=123+9U+3X+3b0.
Therefore 3U+X+b0>=19. But 3U+2X<=22 and b0<=3, so U<=3 is impossible. Thus U=4, and F_s+F_t=12. Both masses are positive multiples of three; (6,6) is impossible by small-mass rigidity at E=1. The mass-three label has D_i=2 and pointwise divisibility, forcing g_i=2 at C0 and zero elsewhere. Consequently b0=2, and it contributes exactly one one-line chart to X. The other mass-nine defect is not pointwise divisible by three, since its value at C0 is one (the pure supports are disjoint). It has at most three double points, so the other pure label contributes at most three one-line charts. Hence X<=4. This contradicts 3U+X+b0>=19 (the left side is at most 18). Finally D=44 would require exactly one class of size one or two and all other classes triples, impossible because the total 45 is divisible by three. Thus D<=43.

## q=87 equality structure

Use the prior finite matrix bound m<=3. If D=45, all fifteen classes are triples and L is a multiple of nine. At E=0 the moment gives 180+L=126+9U+3X, hence 3U+X>=18; 3U+2X<=21 implies U>=5. For U=5,6 the total F_s+F_t=6,3 respectively forces both masses at most six, and small-mass rigidity implies both zero, contradiction. Thus U=7 and X=0, both pure deficits vanish, and L=9. Exactly one pair of distinct projected planes meets in a line. Every other pair meets in a point. For each class the local incidence lemma gives U_P>=1+l_P; the two planes of the exceptional pair have l_P=3, the other thirteen l_P=0. Each neither chart lies on exactly three distinct classes, since r=9 there. Thus sum U_P=21, exactly the lower bound 2*4+13*1. The exceptional pair each contains exactly four neither charts, and all other planes exactly one. This is necessary geometry, not a realizability claim.

## Regression and verification

large-class-capacity.mjs exhausts the two-plane overlap budget (zero rows at E=1, exactly [U,U_P,U_Q,overlap,E_P,E_Q]=[5,3,3,1,2,2] at E=2 before rigidity), the 157 q=86 moment rows (zero saturation survivors), and the 309 q=85 and 296 q=86 relaxed class partitions. It reproduces maxima 45/35 and 43/34 without/with a size-four class. Executed equivalent integer loops prior to committing the JS; no geometric configurations enumerated. Independent review required. These are necessary bounds only.

## Native receipt for preceding PlaneIncidence module

Run 48970043883, job 150618537877, succeeded at ca2a57a91f2ee85706391210786cd2ca86813b89. Exact source PlaneIncidence.lean blob 18dfa1fe10f7c06e23254141dd19a4b0512c1e8a, SHA-256 504670af5ad7df807b8d0f344733526a101ac7d86b3b5d3dd2317ac8442ce254, exit_code 0, Lean 4.33.1. Actual compiler axiom reports: MO460505.PlaneIncidence.neither_bound, multiplicity_bounds, q86_pair_bound, q85_pair_bounds each [propext, Quot.sound]. Artifact 16614513569, 5312 bytes, digest sha256:18bb5112d1741f20904d579d2df569700314c7d900b3989184c470cb757f8683; logs and metadata checked, ZIP not independently extracted. This is arithmetic native acceptance, not a catalog submission.
