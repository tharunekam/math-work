# Rational affine correlations between finite cubic-span rows

Let A be a finite n-site ordinary B₃ set of integers of diameter L≤D n³. For coprime positive r,s with H=max(r,s)≥2 and either orientation, every partial affine identification F(x)=(±r x+t)/s of A with itself leaves at least en unmatched sites asymptotically, where

    e(D,H)=sup_{j≥1} [1−(18D/H^j)^(1/3)]₊/j.

Here the error in the lower bound is o(1) for fixed D,H as n→∞; the exact finite inequality is below. It holds at a single endpoint with no hypotheses on earlier prefixes, and applies uniformly to ratios arbitrarily close to 1 via the integer height H. One may assume t integral whenever even one integer input has integer output. For a more general rational intercept and reduced slope ±r/s, an integral pair likewise makes the intercept an integer divided by s.

Let D_A be the positive differences using only these n sites. Write m=|{d∈D_A : (r/s)d∉D_A}|. Then along every such sequence of finite rows

    liminf m/n² ≥ u(1−u),      u=min{1/2,e(D,H)}.

There is no requirement that the chosen finite rows be prefixes of a fixed infinite sequence. For r/s=1/3 the order of this lower bound in D, namely 1/log D, is sharp by the invariant Bose construction in *FrobeniusGapChains.md*.

## Lattice compression under iteration

Put k=|{a∈A:F(a)∉A}|. For each j at least n−jk inputs survive j consecutive iterations in A: at each step, injectivity of the current affine map allows at most k additional failures. Write F^j(x)=((±r)^j x+T_j)/s^j with a common integer T_j. All surviving x therefore occupy one residue class modulo s^j. Their images occupy one residue class modulo r^j: for any two of them s^j(y−y')=(±r)^j(x−x'), and the two powers are relatively prime. Thus either the starts or the ends of these paths lie in a single progression of step H^j inside A. Dividing that residue class by its step after translation preserves B₃. An m'-point B₃ row of diameter at most V has binom(m'+2,3) distinct unordered triple sums in an interval of length 3V. Hence

    n−jk ≤ (18L/H^j+6)^(1/3).

This proves the claimed vertex deficit. For the gap statement apply the finite edge-count lemma in *QuadraticGapErrorThreshold.md* to the source rA with host sA. Each missing edge corresponds bijectively to a missing positive gap. Unless m≥n²/4−O(n^(3/2)), a signed template covers K>n/2 sites, giving a map of the indicated slope with k=n−K exceptions. Its outsiders miss at least K−2 edges each; thus m≥k(n−k−2). Passing to a subsequence realizing the liminf and using monotonicity of x(1−x) for 0≤x≤1/2 gives the stated lower bound.

The dependence on H does not require it to be fixed in applications: take j as a fixed integer in the explicit finite inequality, or replace H by its universal lower bound 2.

## Cycles of cross-row identifications

Consider a fixed finite connected graph of rows A_i of equal size n, each of diameter at most D n³. On an edge i→j prescribe a positive rational ratio λ_e. Let m_e count the positive A_i gaps whose λ_e-multiple is absent from D_(A_j). All statements use the complete finite row gap sets. The error is the same for the reverse edge with inverse ratio, because multiplication gives a bijection on the matched pairs of gap labels. If m_e=o(n²) for each edge, there is, for all sufficiently large n, one system of rational affine maps T_i putting all rows into a common coordinate such that

* the relative map T_j∘T_i^(-1) has absolute slope λ_e and takes 1−o(1) of A_i into A_j;
* the composition along every closed walk is exactly the identity on the ambient rational line, including its translation and orientation;
* after pulling all rows back by T_i^(-1), their shared intersection has n−o(n) sites.

In particular a prescribed cycle with product of ratios not equal to 1 forces a positive quadratic-scale discrepancy in at least one edge, with a lower fraction depending only on D and the cycle length. Two different rational scale factors between the same two rows cannot both have o(n²) missing matches. These claims allow the multipliers and offsets to vary with n.

For the proof extract one signed affine partial identification from each near-complete edge by the finite majority estimate. It is unique for large n since two distinct templates intersect in at most two sites. It misses k_e=o(n) sites, and the inverse misses the same number because row sizes agree. A traversal of any fixed closed walk gives a partial self-identification with at most K=∑ k_e unmatched sites, counting traversals with multiplicity. If the absolute composite slope has reduced height H≥2, the lattice compression bound with H replaced by 2 forces K≥(e(D,2)−o(1))n. If the slope is +1 with nonzero translation, at most one input can match by B₂; if the slope is −1, at most two can match by B₂ and uniqueness of the corresponding pair sum. Thus every fixed fundamental cycle is exactly the identity. Since the finite graph has a fixed spanning tree, all cycle compositions are then identities simultaneously. Take T_i to be the tree-path composition from a reference row, and pull back the finitely many exceptional sets along the corresponding injective paths. This yields the common intersection claim.

Quantitatively, for a nonidentity walk of length h, some k_e/n is at least (e(D,2)−o(1))/h, unless the edge previously lacked a majority template and already had m_e≥n²/4−o(n²). Whenever k_e≤n/2, m_e≥k_e(n−k_e−2). This gives the explicit lower fraction v(1−v) with v=min{1/2,e(D,2)/h} for the largest discrepancy. The one-row and network statements control finite physical four-site coincidences of scaled differences.
