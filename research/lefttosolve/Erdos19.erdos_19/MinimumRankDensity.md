# Minimum-rank mobile lines in a failed deletion coloring

Let K be a finite family of distinct subsets of n points, with distinct members meeting in at most one point. Delete a minimum-size member x, put t=|x|≥3, and properly color the remaining members with n colors. Assume K has no proper n-coloring. The statements below first concern this one deletion. Write m′=|K|, T for the remaining members meeting x, and S for the members of T which are the unique member of T in their color. A failed extension forces each color to meet x, so |T|≥n and |S|≥2n−|T|. Every y in S also meets a remaining member of each color. Otherwise y can move to a color missing it and x can take its old color. Put d=⌊(n−1)/(t−1)⌋. At most d members pass through a point, since their other points are disjoint.

## At least t² mobile lines of size exactly t

For each point of x, the other points of all its blockers are outside x and disjoint within its pencil. Each blocker belongs to one pencil. Thus the sum over T of |A|−1 is at most t(n−t). The excess over the baseline (t−1)|T| bounds the number of members of S larger than t. For Y₀={y∈S : |y|=t}, this gives

    |Y₀| ≥ 2n−|T|−t(n−t)+(t−1)|T|
          = t²+(t−2)(|T|−n) ≥ t².

Either two members y,z of Y₀ are disjoint, or all members of Y₀ and x share one point p. Indeed in the intersecting case with no common point, for each v∈x choose a line in Y₀ missing v. The lines through v in Y₀∪{x} hit that line at distinct points, so their number including x is at most t. Summing over v gives |Y₀|≤t(t−1), a contradiction.

## A local bound and its hereditary consequence

Set H(t)=2d+2(t−1)²+t². In the disjoint case take the designated x,y,z above. In the pencil case take any two distinct members y,z of Y₀. Every color meets all three designated lines. Write p₁,p₂ for the numbers of singleton and two-member color classes. Counting the m′−1 colored lines gives 3n+1−m′≤2p₁+p₂.

If y,z are disjoint, singleton members meet every pair of designated lines, while at least one member of each two-member class meets a pair. Across the three pairs this charges 3p₁+p₂ distinct entries, counting the pair label. The two intersecting pairs each have at most d+(t−1)² common hitters. A line hitting away from their shared point is determined by its two hit points. The disjoint pair has at most t² common hitters by the same argument. Therefore 2p₁+p₂≤H(t).

If x,y,z share p, assign each singleton or two-member class containing a line through p its weight 2 or 1. At most d such colors occur, since a different line through p is needed for each, for a charge at most 2d. Within the remaining classes a singleton hits all three pairs, and a two-member class supplies a member hitting at least one pair. For each designated pair, common hitters avoiding p number at most (t−1)², by their points of intersection away from p. This bounds the remaining charge by 3(t−1)². Hence 2p₁+p₂≤2d+3(t−1)²≤H(t).

Consequently m′+H(t)≥3n+1. This local conclusion uses only a minimum rank and a colorable deletion. For a full family with m lines and all sizes in [r,R], where r≥3, a hereditary sufficient condition is

    m + max_{r≤t≤R} H(t) ≤ 3n.

Apply the local argument to a smallest noncolorable subfamily, whose own minimum rank can differ from that of the full family. Under this condition it cannot exist. The simpler bound m+2⌊(n−1)/(r−1)⌋+2(R−1)²+R²≤3n also suffices. Neither condition requires n>R². For n=1000 and ranks 5 through 8 the four H values are 555,484,453,446. The maximum certifies m≤2445.

## A quadratic density bound with variable line sizes

Take Y={y∈S : |y|≤2t−2}. Each member of S outside Y consumes at least t−1 units of excess over the blocker baseline. Direct substitution eliminates |T| and gives

    (t−1)|Y| ≥ (t−1)(2n−|T|)−t(n−t)+(t−1)|T|
              = (t−2)n+t².

Let b=⌈((t−2)n+t²)/(t−1)⌉, M=d+(t−1)(2t−3), and D={A∈K : A is disjoint from x}. Every y∈Y meets at least n colored lines. At most M lines of K meet both x and y, since a line through their shared point has at most d choices and an off-point common hitter is determined by its two hits. One of the M positions is occupied by x. Thus y meets at least max(0,n+1−M) members of D. Conversely A∈D meets at most t|A| members of Y, which are determined by their two hits in x and A. With s=|D|, u=∑_{A∈D}|A|, L=b·max(0,n+1−M), and V=(n−t)(n−t−1), this implies L≤tu.

The members of D use only points outside x. Counting ordered pairs on them gives ∑|A|(|A|−1)≤V. Cauchy–Schwarz therefore gives u²≤s(V+u). For L>0, monotonicity of z²/(V+z) for z≥0 gives

    s ≥ L²/(t²V+tL),       m′=1+|T|+s ≥ n+1+⌈L²/(t²V+tL)⌉.

For L=0 the bound is the elementary m′≥n+1. No maximum-rank hypothesis on any member is used. At fixed t, the coefficient of n² in the lower bound is C²/(t²+tC), where C=((t−2)/(t−1))². At n=1000, t=4, the values are b=672, M=348, L=438816, V=991020. The bound requires at least 10934 disjoint lines and m′≥11935.

For a coloring theorem about a full family, it suffices that m be strictly below the resulting m′ lower bound at every possible minimum t of a minimal noncolorable subfamily. One may intersect the rank interval with t(t−1)<n−1: a noncolorable subfamily has at least n+1 lines and uses at most n(n−1) ordered point pairs. Testing only the original family's minimum t proves the deletion obstruction at that rank, not a hereditary coloring theorem.

The complete range H(t), the original graph conclusion for bounded ranks,
and the example with mixed multiplicities five through eight are now
kernel-checked in `MinimumRange.lean` and `NonuniformConfigurations.lean`.
`MinimumMobileLines.lean` also proves a rank-weighted density obstruction.
The original range verification is archived in its
[checker receipt](receipts/47471134727/receipt.json). The version of the
quadratic cardinality bound formalized below retains the unrounded
mobile count. The slightly sharper ceiling-first version above is a
mathematical derivation.

## Integer formulation used by the second-moment proof

Write q=max(0,n+1−M), Λ=((t−2)n+t²)q, and T₀=t(t−1). The capped-mobile
count gives Λ≤T₀u directly. From u²≤s(V+u) one obtains

    Λ² ≤ s(T₀²V+T₀Λ).

To see this without division, multiply both sides by V+u. The terms Λ²V
and Λ²u are respectively bounded by T₀²u²V and T₀Λu². Apply the
second-moment inequality and cancel V+u when positive. When V+u=0, Λ=0.
The resulting test uses the unrounded mobile-count bound and is slightly
weaker than first rounding b upward. It permits every shared vertex to
belong to either four or five cliques, in any mixture, for n=1000 and at
most 11916 shared vertices. `VariableDensity.lean` and `VariableRange.lean`
prove this implication, the hereditary coloring criterion, and the graph
example. [Second-moment checker receipt](receipts/47472030202/receipt.json)
