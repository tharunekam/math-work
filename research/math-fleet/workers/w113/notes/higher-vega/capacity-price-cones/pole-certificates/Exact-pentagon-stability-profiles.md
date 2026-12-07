# Exact class-mass profiles for every positive sparse-half level on a pentagon

Write β for the minimum unordered energy of a physical half. Fix an arbitrary 0<b≤1/50, put δ=1/50−b, and define

    A = (1/2 + √(9/100+8δ))/4,
    L = 1−4A,
    U = 1/2−√(1/4−4A²).

For every finite weighted graph of total mass one with β≥b and a C₅ homomorphism, the masses P₀,…,P₄ of its assigned classes satisfy **L≤Pᵢ≤U**. Both endpoints are attained, for every positive b, by complete weighted pentagons. For the edit conclusions suppose additionally 0≤δ≤10⁻⁴. The exact supremum of the unordered missing consecutive edge weight, over all such graphs and assignments, is **10δ**. It remains the supremum when the edit distance is minimized over all five-partitions. More precisely, on the original five classes,

    missing edge weight + (1/100) Σᵢ |Pᵢ−Pᵢ₊₁| ≤ 10δ.

If the assignment to C₅ has violating edges of total unordered weight η, delete just those edges. Applying the result with δ=ε+η when β≥1/50−ε gives the same class profiles; the bound on total symmetric difference adds η. The original graph may thus be arbitrary. The formulas apply also to graphons with a fixed measurable assignment, using the pushed-forward five masses and the same fractional half probes.

## Exact feasible region of the five masses

Complete all edges allowed by the given homomorphism. This preserves the five masses and increases every half energy weakly. Thus the five-mass projection at level b is exactly the same as for complete weighted pentagons.

**Exact physical formula.** If any independent pair has total mass at least 1/2, the complete pentagon admits an independent half and β=0. Otherwise, for every normalized nonnegative five-vector P,

    β(C₅,P) = min_{ordered distinct nonadjacent i,j} Pⱼ(1/2−Pᵢ−Pⱼ).

To realize a listed value, fill both i and j and add 1/2−Pᵢ−Pⱼ from the third site adjacent to j alone among them. This is feasible: the two omitted sites are nonadjacent and have total capacity at most 1/2. For the converse choose an endpoint minimizing half with at most one partial coordinate, obtained by minimizing along two-coordinate mass transfers (the energy is concave along such a segment). If its fully occupied sites contain an independent pair i,j, every unit of remaining mass sees at least one of i,j, so its energy is at least min(Pᵢ,Pⱼ)(1/2−Pᵢ−Pⱼ).

The other possible fully occupied sets are cliques of size at most two. A single full site a with one partial neighbor has energy P_a(1/2−P_a), at least the listed cost using a and any nonneighbor. A full site with an independent partial site would give an independent half. If two full sites a,c are adjacent and the partial site meets at least one of them, their full and partial interactions cost at least P_j(1/2−P_j) for such a full neighbor j. If the partial site k misses both, fill a,k and add from c. The replacement is feasible, and its cost P_a(1/2−P_a−P_k) is at most P_aP_c since k had capacity at least the formerly partial mass. In the no-partial case two adjacent full sites already have cost P_a(1/2−P_a). No positive support can fit the whole half in a single site under the present assumption. This proves the formula, including possible zero coordinates by continuity (or by discarding their empty selections).

In particular the ten inequalities Pⱼ(1/2−Pᵢ−Pⱼ)≥b are globally necessary and sufficient for any b>0. They enforce positive masses and exclude every independent half. With g(x)=1/2−x−b/x for x>0 they are exactly Pᵢ≤g(Pⱼ). Because g is concave, every positive superlevel is convex. Reflection about a specified site therefore allows its coordinate extrema to be found on reflection-symmetric profiles. There is a further concavity statement on the full convex closed set of masses with all independent pair masses ≤1/2. There, √β is the minimum of ten geometric means of pairs of nonnegative affine functions. Each geometric mean is concave and their pointwise minimum is concave. Equivalently, the lifted positive superlevel √β≥t has a representation by ten rotated second-order cones and the obvious linear constraints when t≥0.
 
## Exact minimum

For each independent pair, z=Pᵢ+Pⱼ satisfies (z/2)(1/2−z)≥b by applying the two oriented inequalities and using min(Pᵢ,Pⱼ)≤z/2. The larger root gives z≤2A, equivalently b=A(1/2−2A). The other four sites can be covered by two independent pairs, giving P₀≥1−4A=L. This is attained by (L,A,A,A,A). For a mixed (L,A) pair the lower product exceeds or equals b since

    L(1/2−L−A)−b = 10(A−1/5)(1/4−A) ≥ 0.

The equal (A,A) pairs attain b. Here 1/5≤A<1/4. The exact physical formula gives full minimum b.

## Exact maximum

By reflection write the profile as (M,a,c,c,a), with M+2a+2c=1. The independent pair of mass a at both sites enforces a≤A. Therefore c≥c₀=(1−M)/2−A. For any x>0, g(x)≤1/2−2√b by the arithmetic–geometric mean inequality; hence every feasible M≤1/2−2√b. It follows that c₀≥√b+1/4−A≥√b. Since g is nonincreasing on that entire interval, M≤g(c)≤g(c₀). The function g((1−M)/2−A)−M is strictly decreasing: its derivative is −(1+b/c₀²)/2. At its unique relevant zero,

    (c₀)²+(2A−1/2)c₀ = b = A(1/2−2A),
    c₀ = (1/2−2A + √(1/4−4A²))/2,
    M = 1/2−√(1/4−4A²) = U.

Thus M≤U. The vector (U,A,C,C,A), where C=(1−U−2A)/2, is feasible. Indeed A≥1/5 gives U≥A≥C, since U≥A is equivalent to 5A²≥A. The (A,A) independent pair and the two (U,C) independent pairs attain b at the lightest possible partial cost. For the remaining (A,C) pairs, C(1/2−A−C)≥C(1/2−U−C)=b. The displayed formula gives C>0. These inequalities verify all ten orientations, proving attainment via the exact sparse-half formula throughout 0<b≤1/50. As b tends to zero through positive values the extreme masses tend to 0 and 1/2; at b=0 the entire simplex is feasible. At δ=0 both extrema are 1/5. Their one-sided derivatives in δ at zero recover −40/3 and 80/9.

## Equality profiles and a rational parametrization

The two mass profiles just exhibited are the only ones attaining their respective coordinate extrema, up to choice of the distinguished site and its cycle symmetries. For L at site 0 the two independent pairs covering its complement both have mass 2A. The bound b≤min(Pᵢ,Pⱼ)(1/2−2A)=min(Pᵢ,Pⱼ)·b/A forces both entries of each pair to equal A. For U at site 0, reflection yields the displayed symmetric maximizer with a=A: otherwise c>c₀≥√b and strict decrease gives M<g(c₀). Therefore the original independent sites 1,4 have sum 2A and each equals A. The average of the other two masses is C, while U≤g(P₂) and U≤g(P₃). Strict concavity of g and g(C)=U force P₂=P₃=C.

A rational parameter gives all levels and both sharp profiles without evaluating a square root. For 1/2≤u<1 let D=2(1+u²). Then

    A = u/D,                 b = u(1−u)² / D²,
    lower profile = (2(1−u)²,u,u,u,u) / D,
    upper profile = (2u²,u,1−u,1−u,u) / D.

Indeed 4A=2u/(1+u²), and 2√(1/4−4A²)=(1−u²)/(1+u²). As u increases, A increases strictly from 1/5 to 1/4 and b=A(1/2−2A) decreases strictly from 1/50 to zero. Thus these finite formulas parametrize the entire positive spectrum. The companion integer checker tests the sparse-half formula separately against every extreme half on a lattice of labeled capacities and verifies exact attainment on rational parameter values spanning this whole range.

## A sharp edge-edit bound with a balance correction

For each adjacent pair a=i, c=i+1 let k=i+3 be their common nonneighbor, let r_a=1/2−P_a−P_k and r_c=1/2−P_c−P_k, and write H_i for the actual edge weight between the pair in the source. Filling a,k and taking the fraction r_a/P_c of c gives energy (r_a/P_c)H_i. Interchanging a,c gives another genuine half. Hence

    H_i ≥ b·max(P_c/r_a, P_a/r_c).

Set x_i=P_i−1/5, B=max|x_i| and T=Σ|x_i−x_i₊₁|. The preliminary mass estimate gives B≤(40/3)10⁻⁴<1/700, and B≤T/2 because a closed cyclic order has total variation at least twice its range. In particular

    Σ P_i P_i₊₁ ≤ 1/5+5B² ≤ 1/5+T/280.

To control the sum of maxima, split each into its mean and half its absolute difference. For u=x_a+x_k the first ratio has expansion

    P_c/r_a = 2+10x_c+20u + (10x_c+20u)u/(1/10−u).

The remainder has absolute size at most 1031B², since |u|≤2B and 1/10−2B>97/1000. By cyclic symmetry and Σx=0 the linear terms cancel in the sum of all five means. Thus the sum of the means is at least 10−5155B². Meanwhile the half differences are exactly

    (1/2)|P_c/r_a−P_a/r_c|
      = |P_c−P_a| · |1/2−P_a−P_c−P_k|/(2r_a r_c)
      ≥ |P_c−P_a| · (95/1000)/(2(103/1000)²).

It follows, using B²≤T/1400, that the sum of all five maxima is at least 10+(3/4)T. Subtract the resulting lower bound for ΣH_i from the capacity ΣP_iP_i₊₁. The bound b≥199/10000 gives

    missing ≤ 1/5−10b−((3/4)b−1/280)T ≤ 10δ−T/100.

## Attaining the sharp supremum

For a graphon on a balanced complete pentagon set every allowed kernel value to 1−50δ. All half energies are multiplied by this constant, so β=b and the missing weight in the balanced partition is 10δ. For an alternative partition with complete pentagon K and original template H₀, write D₋=E(H₀)∖E(K) and D₊=E(K)∖E(H₀). The edit change is (1−100δ)|D₋|+|D₊|≥0. This attains the sharp optimized distance too.

For finite simple graphs fix 0<d'<50δ. Split each balanced class into n equal vertices, then delete, independently with probability d', each edge between consecutive classes. There are choices for which the number deleted in any rectangle S×T within any one class pair differs from d' times the number of possible edges by at most 3n^{3/2}. To see this, Hoeffding's inequality gives failure probability at most 2 exp(−18n) per rectangle, and there are at most 5·4ⁿ rectangles in all. The same discrepancy controls fractional selections by integrating over their level sets. Thus the finite β is at least (1−d')/50−O(n^{-1/2})>b for large n. Every alternative five-partition divides each original consecutive class pair into at most 25 rectangles. The same discrepancy then gives its full edit distance at least d'/5−O(n^{-1/2}), uniformly in the partition, by the preceding D₋,D₊ argument. Send n→∞ and d'↑50δ. This proves the exact pointwise supremum in the finite problem. For δ=0 the complete balanced pentagon attains zero.

The rational constants and exact polynomial identities are checked by `verify-exact-pentagon-profiles.py`. The companion first-order note gives an independent explicit projective-plane family for the sharp coefficient 10.
