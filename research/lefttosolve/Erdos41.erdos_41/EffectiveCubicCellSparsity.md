# An effective finite obstruction for occupied cubic cells

For every 0<ε,ρ≤1 there is an explicit integer n₀(ε,ρ) with this property for every finite or infinite integer B₃ set A. In any n≥n₀ consecutive dyadic rank shells [2^k,2^(k+1)) with k≥0, fewer than ρn shells have at least ε2^k occupied cells [i³,(i+1)³). The bound is independent of the starting shell and A. It involves only the finite recursion below. In particular the unconditional logarithmic sparsity in UnconditionalCubicCellLogSparsity.md needs neither an infinite tangent nor an ergodic theorem.

## Parameters

Set p=ε/4, J=ceil(200 log(2/p)), d₀=0. For j=0,…,J−1 choose integers

    l_j = d_j + ceil(log₂(100/p²)) + 5,
    B_j = ceil(10J(l_j+1)/ρ),              D_j = l_j+B_j,
    m_j = (ε/2) 2^(−D_j),                 t_j = 3(D_j+1)+4,
    d_(j+1) = t_j+8+ceil(2000/(ρ p² m_j)).

Here m_j is a positive real lower mass, not an integer parameter. One may take n₀=ceil(50(J+1)(d_J+3)/ρ). These bounds favor a transparent finite proof over size. All indices used in the proof are finite. In particular no numerical claim that this recursion is practical is needed.

## Good outer shells have an earlier sufficiently rich shell at every requested distance

Assume ≥ρn indices k in the run are rich. Denote them by G. For a given j discard k∈G for which there is no k′∈G with l_j≤k−k′≤D_j. Two discarded indices cannot have difference in [l_j,D_j], because the earlier is itself in G. Partition the run into consecutive blocks of length B_j+1, allowing a shorter last block. In each block all discarded indices span fewer than l_j index units and there are at most l_j of them. Thus at most (l_j+1)(1+n/B_j) indices are discarded at this j. Across all j the contribution is ≤J(d_J+1)+ρn/10. Discard also k<d_J+3 so the actual cubic cells are finer than all auxiliary grids. By the chosen n₀ there remain at least ρn/2 good rich outer shells.

Fix a remaining k, set b=2^k, R=8b³. The actual outer vertices in [b³,(2b)³) belong, after division by R, to [1/8,1). For each occupied root cell choose one representative vertex. Let f be the indicator of the union of the corresponding whole cubic cells, normalized by R in physical position. It is supported on [0,1], takes values in [0,1], and has integral at least (3/8)ε≥p because every cell has normalized length ≥3/(8b). Its mass in a single cell is ≤3/(2b)=3R^(−1/3). Sending the cell to its representative moves points at most 3/(2b).

## A clean dyadic frequency range via a finite L² identity

Let F_d be the average of f on each dyadic subinterval of [0,1] of length 2^(−d), extended by zero. Increment vectors for a nested sequence of such partitions are orthogonal, since each new-minus-old average has zero integral on every old bin. Let v=∫f and E_j=||F_(d_j)||²₂. We have E₀=v², E_J≤v, and ||F_(d_(j+1))−F_(d_j)||²₂=E_(j+1)−E_j. Some j has E_(j+1)≤1.01 E_j, since otherwise (1.01)^J E₀>E₀/p≥v. Write G₀=F_(d_j), G₁=F_(d_(j+1)). Then ||G₁−G₀||₂≤0.1 sqrt(E_j). The required number of nested refinements is only O(log(1/ε)). This uses finite sums of bin averages.

Write s=2^(−d_j). The old step function has ||G₀||²₂≥p². Translation by v can change it only within |v| of a bin boundary, of total measure ≤(1/s+1)|v|. Thus when |v|≤s p²/10,

    ∫ G₀(y)G₀(y+v) dy ≥ E_j−2|v|/s ≥ 4E_j/5.

Cauchy–Schwarz shows that replacing G₀ by G₁ in both factors costs at most (1+sqrt(1.01)) sqrt(E_j) ||G₁−G₀||₂<0.21 E_j. We may thus use the lower bound p²/2 uniformly in all those v.

For this j use an earlier rich k′ with l_j≤k−k′≤D_j. Its chosen old vertices, divided by R, have locations x in [2^(−3(D_j+1)), 2^(−3l_j)] and total mass at least m_j when each has mass R^(−1/3). For each integer t between t_j and d_(j+1)−4 set θ=2^(−t). The choices ensure θ≤x/16, |x±θ/2|≤s p²/10 and 2^(−d_(j+1))≤θ/16. Integrating the autocorrelation lower bound over [x−θ/2,x+θ/2] gives

    ∫∫ 1_{|x+y−z|≤θ/2} G₁(y)G₁(z) dy dz ≥ θ p²/2.

Transport G₁ back to f within each fine grid bin; their masses agree on every bin. Then send each part of f to its actual chosen vertex. Each motion per coordinate is ≤2^(−d_(j+1))+3/(2b)≤θ/8 because k≥d_J+3. All previously counted mass therefore has |x+y−z|≤θ after transport. Each of the two outer representative weights is at most 3R^(−1/3). After summing over old vertices, if C_(k,t) counts triples of actual vertices (a,y,z) with a in the chosen old shell, y,z in the chosen outer shell and |a+y−z|≤Rθ, this yields

    C_(k,t)/(Rθ) ≥ m_j p²/18.

All counted signed representations are proper. The physical scale separation forces z≠a, and z=y would give |a|≤Rθ, excluded since x≥16θ.

## The integer budget contradicts the number of rich rows

A good k has more than 2000/(ρ p² m_j) usable t at its selected j. Its total normalized charge exceeds 100/ρ. Summing over ≥ρn/2 good k costs more than 50n.

Group the same entries by the absolute resolution exponent h=3k+3−t, so Rθ=2^h and h≥0. A proper signed value determines its negative vertex and unordered positive pair by B₃; scale separation distinguishes the old and outer positive vertex. For a fixed h any actual triple occurs for at most one k because the chosen outer vertex belongs to the disjoint physical shell [2^(3k),2^(3(k+1))). For that k, h determines t. Thus all its charges together are at most (2·2^h+1)/2^h≤3. The number of possible h is at most 3n+d_J+4, so the grand total is less than 15n for the chosen n₀. This contradicts the lower bound.

For the upper logarithmic Banach conclusion, in a dyadic shell the harmonic weight of the occupied indices is bounded by their number divided by 2^k. All but ρn shells contribute ≤ε each, and the others ≤1 each. Two incomplete edge shells add only a constant. Let ε,ρ tend to zero. A fixed enlargement by H neighboring root cells changes the occupation bound only by a fixed factor and edge effects, or follows by individually translating the log-null set.

## Rate, growing empty runs, and a conditional root criterion

Write log* x for the number of successive base-two logarithms needed to fall below 2, and use harmless fixed lower cutoffs for small arguments. There are absolute C,c>0 such that for all sufficiently long root-index windows [U,V], and every finite or infinite integer B₃ set,

    (1/log(V/U)) ∑_{U≤k≤V, cell k occupied} 1/k
         ≤ C exp(−c log* log(V/U)).

To check the inversion, set ε=ρ=1/u, u≥2, and P=ceil(10⁸u⁵(J+10)³). The displayed recursion gives d_(j+1)+1 ≤ 2^[P(d_j+1)] and n₀≤2^[P(d_J+1)]. For K_j=max(P,d_j+1)≥4 one step is bounded by three iterations of x↦2^x started at K_j, since P(d_j+1)≤K_j²≤2^K_j. Also log* P=O(log(2u)) and J=O(log(2u)). Thus log* n₀≤C₀ log(2u) for an absolute C₀. For n dyadic shells choose u=exp(log* n/(4C₀)) once n is large. Then log* n₀<log* n, hence n≥n₀. The occupancy average is at most 2/u up to edge terms.

The harmonic proportion within H cells of any occupied cell is at most C[log(2H+2)/log(V/U) + H exp(−c log* log(V/U))] for 1≤H≤exp((c/2)log* log(V/U)). Indices or neighbors below 2H+2 cost O(log(2H+2)) unnormalized. Above this cutoff each first-coordinate harmonic weight is at most a fixed multiple of its neighbor's, with at most 2H+1 preimages. The expanded interval has log length comparable to the original length, counting a possible bounded-log additive edge. In particular the empty run length may grow as floor(exp((c/2)log* log(V/U))) while the occupied-neighborhood proportion still goes to zero uniformly over the input and starting index. For an initial log window this implies growing cubic-cell radii of order exp(c′ log* k) are missed at logarithmic density one, with some c′>0. The uniform statement uses the window length in its variable radius.

Let M_k count particles in the kth cubic cell. If M_k≤exp(c′ log* k) eventually for sufficiently small absolute c′>0, then

    (1/log T) ∑_{1≤k≤T} M_k/k → 0.

Indeed the running upper envelope multiplies the preceding initial occupancy rate, and log* log T differs from log* T by a bounded amount. Partial summation, or integrating the counting function A(s³)/s², then gives vanishing initial logarithmic mean of A(s³)/s. In particular liminf A(x)/x^(1/3)=0 in this multiplicity-growth class. Conversely a hypothetical positive-lower-density candidate necessarily places all nonvanishing harmonic particle mass in cubic cells of multiplicity exceeding exp(c′ log* T) when averaged over k≤T. These rates are extremely slow and do not bound the multiplicity of an arbitrary B₃ set.

The effective statement applies to arbitrary multiplicities inside a selected occupied cell; the proof uses just one representative there. It places no upper bound on the count of the unselected vertices, which is the remaining distinction from the Erdős root.
