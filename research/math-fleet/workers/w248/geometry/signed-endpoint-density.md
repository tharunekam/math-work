# Sum of actual first-ball collisions over all congruence levels

In the registered signed modular Cayley graph and its projective version, the integral radius-⌊3.408 log n⌋ ball embeds exactly modulo n for all n≤N except O(N^0.9983) integers. At radius ⌊3.4 log n⌋ the exceptional count improves to O(N^0.947). More strongly the same bounds hold for the **sum over all n≤N of the number of unordered pairs of distinct integral ball vertices having the same finite image**. Consequently they bound the total ball-size loss as well. All logarithms are natural.

The older original density result e3f77094036dd419e391e42cbab0d4bafa8ba00d used two halves of a principal spelling to reach 3.36. Here one physical endpoint and its integral matrix difference determine both the second endpoint and the modulus. This permits the exact moment pressure of a single positive free-product normal form.

## The difference matrix determines the level

Take projective integral ball vertices g,h colliding at n≥3. Choose determinant-one signed representatives with g−h=nX, where X is a nonzero integral matrix. For signed balls the two matrices are already specified. If det X=0, then gh⁻¹=I+nXh⁻¹ has determinant one and trace two by the two-dimensional determinant expansion. It is nontrivial, so projectively it is a principal parabolic. Such an element has cyclic length at least n, impossible at word length O(log n) for large n. Consequently det X≠0. Taking determinants of g and g−nX gives the exact identity

    n det X = tr(g adj X).

Thus (g,X) determines n and then h=g−nX uniquely. Interchanging the two endpoints and negating X if necessary, ensure that ||g||≥||h|| in the Euclidean operator norm. The triangle inequality gives ||g||≥n||X||/2. The projective sign convention and the bounded choices in assigning a pair to an endpoint affect only an absolute multiplicative constant.

## Exact pressure for positive normal forms

In the four-endpoint integral normal form 96a6c76d892ddf5db67966e886270fde8032c8bb, the interior is a positive word in L=[[1,1],[0,1]] and P=[[1,0],[1,1]]. Split successive equal symbols into runs of positive lengths a_1,…,a_t. Types alternate deterministically after choosing the first of two types. The chart correction is bounded (at most two edge choices). The exact projective length differs by at most a constant from Σ(a_i+1), since each of the t−1 internal type changes costs one. The signed metric only reduces the candidate count relative to taking both integral signs of a projective endpoint. Inserting the swap J=[[0,1],[1,0]] between runs turns the positive product into C_{a_1}…C_{a_t} up to exterior orthogonal matrices, where C_a=[[a,1],[1,0]]. Exterior s and sign factors preserve the norm. The identity/empty chart is treated separately.

With p=21 and m=3179/5, the sum over all integral projective or signed vertices v satisfies

    Σ_v m^(−|v|) ||v||^p < ∞.

To verify it, use the nonnegative entries of C_a. On the homogeneous degree-p basis x^{p−i} y^i, substituting (x,y)↦(a x+y,x) yields row coefficients binom(p−i,j)a^{p−i−j} for 0≤j≤p−i. The weighted sum of the letter matrices thus has literal entries

    M_ij = binom(p−i,j) Σ_{a≥1} a^{p−i−j} m^{−a−1},

with zero entries otherwise. For any nonnegative product W, its operator norm satisfies ||W||≤sum of its entries, and that sum is the sum of the two coordinates of W(1,1). Its p-th power is dominated by an absolute constant times the sum of all the p-th degree basis values there. Consequently the normalized p-th moments over all words of t runs are bounded by a fixed positive row times M^t times a fixed positive column. Reversal of the enumeration gives the same sum if one chooses the opposite composition convention.

For x=1/m rational and q≥0, the exact scalar series entering this matrix is

    Σ_{a≥1} a^q x^{a+1}
      = x [Σ_{i=0}^q S(q,i) i! x^i/(1−x)^{i+1} − 1_{q=0}],

where S(q,i) are Stirling numbers of the second kind. The source 689a2eeb399cf2e3728c3f9d37beed2165d216f1 computes all entries over rational numbers and checks a positive integer vector w with Mw≤(9999/10000)w coordinatewise. Its maximal ratio occurs in row 19 (indexed from 0) and equals 6372022604591769475/6373068438082443966. Summing over t now gives the claimed finite moment, with the bounded chart-length and sign factors absorbed once.

## All pairs across all moduli

In a dyadic interval N≤n<2N a pair at radius ≤c log n gives an endpoint v of norm ≥N||X||/2 and length ≤c log(2N). For each fixed X≠0 the positive moment bounds the number of such endpoints by

    C N^(c log m −p) ||X||^(−p).

The four-dimensional integer matrix series Σ_{X≠0}||X||^(−p) converges for p>4. By the level-determination identity there is no further factor from the number of possible n and no further factor for the other endpoint. This bounds even the total number of actual pairs over all those n. In particular it bounds the sum of integral-minus-finite ball sizes, since a finite fiber of size q loses q−1 vertices and contributes q(q−1)/2 pairs. The original signed and projective assertions both follow, without comparing their central sign anomalies.

The rational checker's positive exponential Taylor partial sum proves log(3179/5)<6.45489. It gives 3.408 log m−21<0.9983 and 3.4 log m−21<0.947. Summing dyadic intervals and absorbing the finitely many excluded small n proves the stated bounds. The method in fact works with every c<22/log(3179/5)=3.40827… for density one, with exponent c log m−21 whenever this is positive. This is exact identity of physical balls for the identified density-one family, not a mean approximation of their sphere cardinalities.
