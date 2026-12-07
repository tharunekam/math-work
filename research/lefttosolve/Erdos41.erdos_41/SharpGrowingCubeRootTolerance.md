# The sharp tolerance for the cube-root-cell hole theorem

For every fixed C, the C·a^(2/3)-neighbourhood of an ordinary integer B₃ set has zero upper logarithmic Banach density. The argument in FiniteHereditaryCrossShellHoles.md gives effective moving-window parameters uniformly in the row. The quantifier on C is sharp. If g(x) tends to infinity, there is an actual infinite integer B₃ set A such that

    E_g = ⋃_{a∈A} [a−g(a)a^(2/3), a+g(a)a^(2/3)]

has upper logarithmic Banach density one. The same holds for the one-sided intervals [a−g(a)a^(2/3),a]. The prescribed function may diverge arbitrarily slowly. One may replace it by its nondecreasing eventual minorant and discard a finite initial range. Every fixed-C neighbourhood of that same A still has zero upper logarithmic Banach density.

## A dense finite modular donor and its random affine image

For any prime q>3, put u_j(x) equal to the representative in [0,q) of x^j modulo q. The integers u₁(x)+3q·u₂(x)+(3q)²·u₃(x), for 0≤x<q, are distinct and form an ordinary B₃ row. Equal triple sums imply equality in each of the three digits without carry. Newton's first three identities over the field of q elements recover the three elementary symmetric polynomials and hence the unordered multiset of inputs. These q integers lie in [0,12q³]. Choose by Bertrand's postulate a prime p between 36q³ and 72q³. As triple sums lie in [0,36q³), this donor is still B₃ modulo p.

Apply a uniform affine permutation x↦ux+v over the p-element prime field, u≠0, and choose the standard representatives B⊂[0,p). This transformation preserves modular B₃ and hence ordinary B₃ of B. Two distinct input sites have images uniform over ordered distinct residue pairs. For any fixed interval I of h consecutive residues, the number of B-sites in it has mean μ=qh/p and variance at most μ: the pairwise inclusion covariance for two distinct input sites is nonpositive. Therefore Pr[B∩I=∅]≤1/μ.

## One gluing stage with quantitative coverage

Assume an old finite B₃ set F⊂[0,V] is prescribed. Put r=3V+1 and take an integer M>3r+3V. Then F∪(r+M B) is B₃. In any triple with k donor vertices, its residue modulo M is k r plus the sum of the 3−k old terms. The four intervals [k r,k r+3V], k=0,1,2,3, are disjoint and lie in [0,M). Consequently equality determines k and the old sum. The old multiset is determined by B₃, padding a shorter sum equally on both sides if needed. Subtract old terms and use donor B₃ for the fresh terms. The two populations are disjoint because r>V.

At stage s≥2 choose a prime q so large that h=ceil(s p/q)≤p/8, X=M p exp(−s−1)>max(2r,V+1), and

    M(h+1) ≤ g(X) X^(2/3).

This is possible because p^(1/3)/q is bounded absolutely and

    M(h+1)/X^(2/3) ≤ (s+2)·72^(1/3)·M^(1/3) exp(2(s+1)/3).

Set Y=Mp/2. For every x∈[X,Y], take h consecutive representatives starting at ceil((x−r)/M). They all lie in [0,p) once q is large. Any occupied representative yields a grafted site a≥x with a−x≤M(h+1)≤g(X)X^(2/3)≤g(a)a^(2/3). The probability that x is uncovered is at most 1/s. Integrating against dx/x gives an affine image B for which at least a 1−1/s fraction of [X,Y] in logarithmic measure is covered. Its logarithmic length is s+1−log 2≥s. All bounds are uniform over the previous finite seed once V is fixed.

Iterate s→∞, increasing q enough that X exceeds the preceding endpoint. Each step keeps every earlier vertex, and any two equal triples in the infinite union occur together at some finite stage. The annuli just constructed force upper logarithmic Banach density one for E_g. This also shows why an arbitrary diverging multiplier cannot be absorbed uniformly into the effective cap-free theorem by diagonalization over *all* moving windows.

## A uniform growing tolerance in origin-based averages

There is a computable, extremely slowly growing multiplier g₀ that still gives logarithmic density zero, uniformly over all ordinary B₃ rows, on windows with a prescribed amount of growth in their location. For example use windows of consecutive octaves [k₀,K] of length ≥2√K. For each integer m≥2, the finite theorem and the sparse-bin argument give explicit warmup and window lengths k_m,L_m for the following fixed tolerance: the m·a^(2/3)-neighbourhood occupies on average at most 1/m of such a window. This follows by comparing cells of width proportional to m·T^(2/3) and discarding the O(1) boundary shells or by covering each shell with a fixed number of adjacent shells. For sufficiently large T, a with x∈[a−m a^(2/3),a+m a^(2/3)] and x∈[T,2T] belongs to [T/2,4T]. Increase k_m to handle this inequality and incomplete boundary octaves.

Choose these thresholds increasing, with k_m,L_m≥m, and g₀(2^K) growing so slowly that if g₀(2^K)≥m, both thresholds are at most K^(1/3). One may take the largest admissible m using monotone maxima, ignoring finitely many small K. When K→∞ and K−k₀+1≥2√K, discard at most K^(1/3)+O(1) early octaves, a vanishing fraction. Apply the constant-m estimate to the remainder. To account for neighbouring sites at the final boundary, use m=g₀(2^(K+3)) and the resulting threshold (K+3)^(1/3), and require g₀(x)≤log(2+x) so very distant a cannot cover x. The upper bound is 1/m+o(1)→0, uniformly in A. In particular E_{g₀} has zero logarithmic density measured from the origin, while the construction above realizes its upper logarithmic Banach density one on a single B₃ row.