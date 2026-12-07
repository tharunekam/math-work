# Sidon projections in nested additive groups

This gives a version of the cubic price obstruction that allows arbitrary nonlinear readouts. It requires a Sidon projection and enough independent remaining scalar places. All groups below are abelian and written additively.

## Exact capacity across many levels

Let H_m⊆H_(m+1)⊆⋯⊆H_N be finite subgroups of one group. For m<j≤N choose disjoint sets E_j⊆H_j from a single set S. Assume that every nonzero element has at most g ordered representations x−y with x,y∈S (Sidon means g=1). No compatibility of projections onto previous levels is required. Then

    ∑_(j=m+1)^N |E_j|²/|H_j| ≤ g(1−1/|H_m|) + (∑_j |E_j|)/|H_m|.    (1)

For each j group E_j into the |H_j|/|H_m| cosets of H_m in H_j. If the occupancies are n_t, Cauchy gives ∑ n_t² ≥ |E_j|² |H_m|/|H_j|. Deleting the |E_j| diagonal pairs leaves ordered proper pairs whose differences belong to H_m. Disjoint shells make all such ordered pairs different, so across all j their total is ≤g(|H_m|−1). This proves (1). It is also valid if different j use cosets of H_j, and for arbitrary subsets within those cosets.

For q≥2 suppose S_j⊆H_j are nested, |S_j|=q^j and S has the same bounded difference multiplicity. Use E_j=S_j∖S_(j−1) and N=2m. Already |H_m|≥1+q^m(q^m−1)/g by counting proper old pairs. For m≥1, q^(2m)/|H_m|≤2g. Hence

    ∑_(j=m+1)^(2m) q^(2j)/|H_j| ≤ 3g/(1−1/q)².                  (2)

If sizes are only bounded above and below by fixed multiples of q^j, use fixed-size skips of levels to get disjoint shells of size comparable to q^j. Sum (1) on each residue class of this bounded skip; the octave estimate holds with a constant depending on these size bounds, q and g.

In particular the number of ranks j in each octave with |H_j|≤K q^(2j) is O_q(gK), and the number up to M is O_q(gK log(2M)). For each 0<δ<1, all but O_q(g M^(1−δ)) ranks in [M+1,2M] have |H_j|/q^(2j)>M^(1−δ). The harmonic inequality (2) strictly records more than a count at a single threshold.

## Application to separable digital storage at cubic price

Take q=p a prime and a common fixed digit system with disjoint coordinate blocks. At parameter rank j suppose the first block of the full chart has distinct p^j values in a nested finite F_p-subspace H_j, its span, and as j varies the union of these readout values has ordered difference multiplicity at most g. Suppose some independent remaining block needs at least j−k varying scalar positions. Use canonical digits, radix b≥p, and suppose the retained parameters through rank j give the first n_j≤p^j sites of the full increasing integer row. Assume that on the retained sites the first block still spans H_j and that the remaining block still requires the stipulated positions. These are statements about the actual retained sites; the original unthinned chart is one special case.

At least log_p|H_j|+j−k positions are active. Therefore, at price P_j=a_(n_j)/n_j³,

    P_j ≥ p^(−k−1) |H_j|/p^(2j).

By (2), ∑_(m<j≤2m) 1/P_j ≤ 3g p^(k+1)/(1−1/p)² on every octave. This excludes bounded cubic price and implies the original zero counting liminf whenever the integer row is itself B₃. The proof does not assume that either readout is polynomial, bilinear, additive, or a field multiplication. Bounded difference multiplicity of the first readout must be justified in the application. The separate-coordinate hypothesis ensures that the digit counts add despite arbitrary statistical dependence between blocks.

For example, a graph (x,f(x)) is such a Sidon projection whenever x↦f(x+u)−f(x) is injective for every u≠0 on its full parameter group. More generally uniform g-to-one difference maps suffice. An independent block whose span or number of essential coordinates is at least j−k supplies the other hypothesis. If f is a quadratic with nonsingular polarization then the stronger square-root excess and its quantitative frequency estimate in BilinearCheapRanks.md apply. The filtered estimate here also covers nonquadratic functions and noninjective difference maps.

## Exact perfect levels for arbitrary planar graphs

For the Sidon graph (x,f(x)) assume f(V_j) spans W_j of dimension j at both j=m and j=n>m. For every nonzero u∈V_m, the map x↦f(x+u)−f(x) on V_m is injective with values in W_m. Since both spaces have p^m elements, it fills W_m. In any other coset t+V_m⊂V_n the same difference map must therefore avoid W_m. It follows that x↦f(x) mod W_m is injective on t+V_m: equality for distinct x,y would give a previously filled output for their nonzero old difference y−x. There are at least p^m distinct residues, so dim(W_n/W_m)≥m and n≥2m. This recovers the factor-two spacing of perfect levels for arbitrary planar graph functions. Finite-field squaring in a nested tower of quadratic extensions attains factor two in odd characteristic.

The proof uses old DIFFERENCES within each disjoint shell, an even-order count. The unrestricted B₃ condition alone does not provide a Sidon readout with the independent coordinate count required above.
