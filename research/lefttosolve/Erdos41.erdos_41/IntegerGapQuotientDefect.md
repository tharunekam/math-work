# Gaps lost under exact integer division and the physical cubic threshold

Fix an integer b≥2 and an infinite ordinary B₃ row A⊆ℕ. Write a(H)=|A∩[0,H]| and D=D⁺(A). Count only failures of division having an integer input *and* an integer output:

$$
E_b(H)=|\{d\in[1,H]\cap\mathbb Z:bd\in D,\ d\notin D\}|.
$$

For every fixed λ>0, along **any** sequence H→∞ with a(H)≥λ H^(1/3),

$$
\frac{E_b(H)}{a(H)}\longrightarrow\infty.
$$

A lower cubic bound on intervening scales is unnecessary. If instead E_b(H)=O(a(H)) globally, then a(tH)/a(H)→1 for each fixed real t>0. If E_b is bounded, then A, apart from finitely many sites, splits into r≥1 disjoint radix-b rays with counts a(H)=r log_b H+O(1), and the ordered row is eventually uniformly lacunary. All these estimates concern one fixed infinite row. The assertions allow the constants associated with its normalized residue fibers to depend on A.

## Residue fibers and rank loss

Set F_s={u≥0:bu+s∈A}, 0≤s<b. A is Sidon, so no positive d occurs in more than one fiber's difference set: two such occurrences would give two representations of the old positive gap bd. Conversely every old bd is realized in a residue fiber. Hence the masses from missing quotients add **exactly**:

$$
E_b(H)=\sum_{s<b}|(D^+(F_s)\setminus D)\cap[1,H]|.
$$

For each infinite F_s apply InfiniteGapReconstruction.md to F_s and A. Call the fiber good if, up to finitely many sites, F_s+t_s⊆A for a fixed integer t_s. For every remaining infinite fiber, its summand e_s(H) satisfies e_s(H)/|F_s∩[0,H]|→∞. Treat finite fibers as a constant cost. Each good fiber maps into A by the translation u↦u+t_s. The images for s≠v intersect at most once: a common image z yields the two original vertices b(z−t_s)+s and b(z−t_v)+v of A at fixed nonzero directed distance b(t_v−t_s)+s−v. A second z would repeat that distance.

Fix C≥max(0,max_s t_s) and absorb the finite fibers, exceptional sites, and at most binom(b,2) overlaps into constants. For every η>0 one consequently has a constant K_η depending on A,b,η such that for every H≥1

$$
a(bH)\le a(H+C)+\eta E_b(H)+K_\eta.\tag{1}
$$

The inequality bounds the count of a bad fiber through H by η e_s(H)+K_s; there are only finitely many fibers. This physical comparison is valid for integer or real H, since all counts use upper cutoffs.

## Consequences at critical scales

The finite ordinary B₃ three-sum count gives a(x)≤3(x+1)^(1/3) for x≥0. Iterate (1) from H through L successive arguments of the form x↦x/b+C. For fixed L and H large these decrease, and all defect arguments are at most H. The final argument is at most H/b^L+bC/(b−1). Therefore

$$
a(H)\le 3\big(H/b^L+bC/(b-1)+1\big)^{1/3}
       +L\eta E_b(H)+L K_\eta.
$$

On a sequence with a(H)≥λH^(1/3), choose a fixed L so that 3b^(−L/3)<λ/4. The first term is eventually ≤a(H)/2, and the fixed final constant is o(a(H)). Since η is arbitrarily small, E_b(H)/a(H) tends to infinity along this sequence.

If E_b(H)≤K a(H) globally, divide (1) by a(H) and use a(H+C)≤a(H)+C+1. The limsup of a(bH)/a(H) is ≤1+ηK for every η>0, while monotonicity gives the lower bound one. Iteration and bounding any t between integer powers of b yield slow variation at every positive real dilation. In particular a(H)=H^o(1).

## Bounded defect and exact logarithmic growth

Bounded E_b implies that every infinite F_s is wholly contained in a translate of A by the gap-discrepancy theorem, with zero lost vertices because e_s(H)/|F_s∩[0,H]|→0. The same classification below remains valid whenever every infinite fiber is good, even with finitely many lost vertices.

For large vertices x=bu+s define T(x)=u+t_s. Its image lies in A. After a finite cutoff T is injective by the one-overlap property. Also T(x)<x past a finite cutoff. Choose one cutoff M meeting both conditions and excluding all finite fibers and exceptional sites, and only draw the arrows from x≥M to T(x). The decreasing path from any high vertex reaches one of the finitely many roots below M. Each vertex has at most one incoming arrow, so there are finitely many disjoint chains; at least one is infinite. On each infinite chain in the increasing direction,

$$
x_{k+1}=b x_k+c_k,\qquad c_k=s-bt_s
$$

with c_k in a fixed finite set. Thus x_k=L b^k+O(1) for a real L>0: sum the absolutely convergent series of increments of x_k/b^k, whose tail after multiplying back by b^k is uniformly bounded. A zero limit would keep the increasing integer chain bounded. Each ray contributes log_b H+O(1) vertices. If two limits from distinct rays differed by a power of b, matching their corresponding far-out terms would give bounded nonzero differences between disjoint rays infinitely often. This contradicts Sidon. After reindexing the finitely many rays to distinct leading constants in [1,b), all sufficiently large consecutive ratios are bounded away from one.

For b≥3 the single-ray bound is achieved by {b^k:k≥0}, with E_b=0. At b=3 the only carry in three summands is a triple of a single power, collapsing to one power; both equal length-three sums then have to be that same triple. For b=2, the no-double-gap lemma instead gives E₂(H)=|{d≤H:2d∈D}|. Each sufficiently large finite prefix has quadratically many same-parity pairs, so bounded E₂ is impossible for an infinite row.

For b≥4 any prescribed integer r≥1 is achieved with bounded defect. Choose a finite set of integer positions with distinct positive differences (for example sufficiently widely separated powers of two) and partition it into r four-element subsets. Translate each subset so its least element is zero, and let C_j be the integer with radix-b digits one at that subset and zero elsewhere. Set A={C_j b^k:1≤j≤r, k≥0}. Two distinct shifted four-element patterns overlap in at most one position: two common positions give the same original positive difference, hence the same two original positions, forcing the same part and shift. Triple addition has no carries. A codeword on the left of a triple equality must equal one on the right, because three distinct other patterns cover at most three of its four marked positions. Cancel and repeat. Thus A is ordinary B₃. Each seed C_j is 1 modulo b. A difference divisible by b between two noninitial sites divides to another old gap; if exactly one endpoint is an initial seed divisibility fails, leaving only finitely many seed-seed exceptions. Distinct geometric rays give r log_b H+O(1) as asserted.

The result supplies a necessary condition for positive cubic density in terms of actual missing integer quotients. It gives no general upper bound on E_b for arbitrary rows.
