# A logarithmic rare-distance bound for rational planar configurations

Let A be a finite set of n distinct points in the real Euclidean plane. Write R for the number of positive distances realized by at most n unordered pairs. If A is similar to a planar set with rational coordinates, then

$$
                    n\le 2^R .
$$

The bound is uniform in coordinate height and diameter. Exactly the same conclusion holds for coordinates in a purely transcendental field over the rationals, with unbounded parameter count and unbounded rational-function degree or coefficient size. A more general sufficient condition is a realization of the equality pattern in a conjugation-invariant valued complex field of residue characteristic two on which conjugation acts trivially on residues.

## The geometric input

Dumitrescu and Guha, *Extreme Distances in Multicolored Point Sets*, JGAA 8 (2004), Theorem 3(i), prove that among b blue and r red planar sites, at most b+r unordered blue–red pairs realize the largest blue–red distance. The cases of at most three total sites also satisfy this inequality by counting all cross pairs. The statement concerns the two colors; bounds with three or more colors are different. Source: https://doi.org/10.7155/jgaa.00080 (proof on printed pages 34–35).

## The Gaussian-integer proof

Apply a similarity and a common denominator to regard the sites as Gaussian integers. Let π=1+i. For any nonzero Gaussian integer z=π^k u with π not dividing u, its squared Euclidean norm satisfies v₂(z conjugate(z))=k. Indeed Norm(π)=2, and the real and imaginary components of u have opposite parity, giving odd norm.

Let L be the finite set of exact k=vπ(x−y) realized by distinct sites. For each k in L choose the largest real distance d_k among those segments of exact level k. Squared norms show that every segment with length d_k has exact level k. Group all sites by congruence modulo π^k. Each group divides into at most two congruence classes modulo π^(k+1), because the residue field is F₂. In this group the pairs of exact level k are precisely the pairs of different colors. If d_k occurs in a group, it is the largest bichromatic distance there. The geometric bound gives at most as many d_k-pairs as there are sites in that group. Summing over disjoint groups gives at most n pairs. Distinct levels give distinct d_k.

The site partition starts with one node at depth 0 and ends with one singleton per site after depth max L. Each k in L at most doubles the number of nodes. A depth outside L leaves that number unchanged. Thus n≤2^|L|≤2^R. For n≤1 the inequality holds directly.

## Equal-distance models and arbitrary residue fields

Let E be a field with involution c and a nonarchimedean valuation v, with arbitrary totally ordered value group. Assume v(c(z))=v(z), residue characteristic 2, and that c induces the identity on the residue field κ. Suppose A admits distinct complex-coordinate models z_x in E such that equality of real distances implies equality of nonzero model norms (z_x−z_y)c(z_x−z_y). No converse is necessary.

Let Γ₀ be the finite set of attained values γ=v(z_x−z_y), x≠y. For each γ choose t_γ with v(t_γ)=γ, and label every realized difference of this value by its nonzero residue δ=red((z_x−z_y)/t_γ). Changing orientation changes the sign, and −δ=δ in κ. The squared model norm recovers γ, since its valuation is 2γ. Given γ it recovers δ, since the residue of the norm divided by t_γ c(t_γ) is δ² and Frobenius on any field of characteristic two is injective.

At a fixed γ the equivalence classes for v(x−y)≥γ are the parents, with equality of sites included by convention. The classes for v(x−y)>γ are their children. Fixing a parent basepoint identifies its occupied children with a finite subset of the additive group of κ through red((z_x−z_base)/t_γ). Fix a nonzero attained δ. Translation by δ is a fixed-point-free involution, so the child pairs with difference δ form a matching. Each such pair contributes a disjoint two-color set. Choose the largest Euclidean distance among real segments with label (γ,δ). Every segment of this distance has the same label by norm recovery. The bichromatic diameter bound summed over the disjoint matched pairs shows that it is rare. The resulting distances are distinct for distinct labels.

Let s_γ be the number of nonzero δ attained at this grade across all parents. The children of each individual parent number at most 1+s_γ: subtract any one occupied child from all the others to get distinct, attained, nonzero residues. The sorted attained grades successively refine the single parent into singleton leaves. Consequently

$$
 n \le \prod_{\gamma\in\Gamma_0}(1+s_\gamma)
   \le 2^{\sum_\gamma s_\gamma}\le 2^R .
$$

No discrete value group, common uniformizer, residue finiteness or bound on coefficient size enters this argument.

## Scope and elementary transfer

Consider points with real coordinates given by rational functions of a finite algebraically independent real tuple over Q. Distinct squared lengths give a finite set of nonzero rational functions of the parameters; equality of squared lengths gives rational-function identities. There is a real neighborhood of the given parameter tuple where all denominators and nonzero differences of squared lengths remain nonzero. Include all nonzero squared site separations in this list. By density choose a rational tuple in this neighborhood. It yields a rational planar configuration with exactly the original distance equality partition and distinct sites, hence exactly the same number R. Equivalently one can use the Gaussian Gauss valuation on Q(i)(t_1,…,t_m), with residue F₂(t_1,…,t_m) and conjugation trivial on residues.

The valued criterion also covers a real number field K whenever K(i) has a conjugation-fixed dyadic place at which conjugation induces the identity on residues. It does not hold for all coordinate models. An equilateral triangle cannot admit an equal-distance model of this kind: all three edges would have the same label, but the resulting graph is a disjoint union of complete bipartite graphs. The dyadic place of Q(√7) is another warning about automatic extension, since Q₂(√7)=Q₂(i), so the place splits on adjoining i. These limitations leave the general Erdős 132 theorem open.

## Verification scope

The deductions here are mathematical proofs, with the planar two-color diameter theorem cited from Dumitrescu–Guha. This note is not a Lean checker receipt. The dyadic logarithmic argument is separate from the earlier finite-field and bounded-height approach.

## A positive proportion in a rational similarity image

Normalize a fixed similarity image of the rational plane to Q², set B=A∩Q², b=|B|, k=n−b, and let ℓ be the maximum number of B sites on a line. Assume k>0 and 2k<n+1. Then

$$
 R\ \ge\ {b-\ell\over2}-{k(k-1)\over2(n+1-2k)} .
$$

Choose one q outside B. Any three distinct B sites on a circle centered at q would be noncollinear, and their two independent rational perpendicular bisectors would force q to have rational coordinates. Thus each radius at q reaches at most two B sites. If three noncollinear B sites had rational squared distance to q, subtracting the three squared-distance identities would again give two independent rational linear equations for q. Therefore all B sites at rational squared distance from q lie on a single line. The remaining at least b−ℓ sites supply at least (b−ℓ)/2 distinct distances whose squares are irrational.

There are no B–B edges for any of these labels. The preceding two-neighbor argument holds at every one of the k outside sites, so each label has at most 2k cross edges. Every label of multiplicity greater than n must therefore use at least n+1−2k pairs entirely outside B. Different distance labels use disjoint pairs, and only k(k−1)/2 such pairs are available. Subtracting their maximum possible number gives the displayed bound.

For a sequence with k>0 and liminf b/n≥β>(√5−1)/2, it follows that

$$
 \liminf R/n\ \ge\ {\beta^2+\beta-1\over 2(2\beta-1)} .
$$

Indeed, on any subsequence where ℓ/n tends to zero the finite inequality gives this estimate directly. If instead ℓ/n stays above some fixed ε>0 on a further subsequence, the W50 estimate in line-gap-count.md gives R≥n/2−O_ε(n^(2/3)) there. The displayed constant is increasing on (1/2,1] and is at most 1/2. Passing to further subsequences covers all cases. If some terms have k=0, the dyadic logarithmic theorem ensures divergence on those terms. The linear estimate above is asserted only for the subsequence with k>0. The same argument applies to other normalized real subfields whenever the complemented case of a set entirely in the subfield is known.

## An inverse bound for arbitrary real configurations

Regard the complex plane as a vector space over the Gaussian rationals Q(i). For each one-dimensional Q(i)-subspace H spanned by an actual displacement, let m_H be the maximum number of A sites in an affine coset of H. For each positive realized real distance d let t(d) count the subspaces H carrying a length-d segment. Then, unconditionally,

$$
 R+2\sum_d (t(d)-1)\ \ge\ \sum_H\lceil\log_2 m_H\rceil.
$$

For each such H choose a generator z_H. Normalize every displacement in H by dividing by z_H and record the valuation k at 1+i in Q(i); negative k are allowed. Distinct affine H-cosets are disjoint. Within each occupied coset and fixed k, first group sites modulo displacements of valuation at least k; each resulting parent has at most two classes modulo displacements of valuation strictly larger than k. Pairs of exact grade k are exactly the cross pairs in these two-color blocks. For any real d carried by H, the norm of the normalized displacement is d²/|z_H|², so all length-d segments in that direction have the same k. An affine H-coset with m_H sites realizes at least ceil(log₂ m_H) distinct grades.

For each occurring tag (H,k), take the largest real distance that occurs there. All its realizations inside this tag are cross diameters in disjoint blocks, so they number at most n. A selected d with t(d)=1 is therefore rare. Any d can be selected by at most t(d) tags in total. If t(d)≥2, then t(d)≤2(t(d)−1). Counting the tags proves the bound. More sharply, the error term may count t(d)−1 for rare ambiguous labels and t(d) for abundant ambiguous labels.

In particular, if equally long nonzero displacements always have Gaussian rational ratio, then R≥Σ_H ceil(log₂ m_H). The universal inequality gives information even when the sites do not lie in a single copy of Q². For instance each H contributes at least one, and at any site x the sum of the counts of the other sites in x+H is n−1.

## A parity criterion involving only the realized rotations

Let Γ be the multiplicative subgroup of the complex unit circle generated by −1 and by all ratios u/v of nonzero directed displacements of the same length in A. Suppose no odd number of elements of Γ, allowing repetitions, can sum to zero. Then n≤2^R.

Indeed, on the subring Z[Γ] of C there is a ring homomorphism to F₂ sending every element of Γ to 1. For a sum Σa_g g take the residue of Σa_g modulo 2. This is well-defined because the difference of two presentations of the same element is an integral relation; replacing each negative term −g by a member of Γ converts a relation of odd coefficient sum into a forbidden odd vanishing sum. The coefficient-sum map is multiplicative by expansion. Conversely, existence of the ring map rules out every odd vanishing sum. Equivalently the additive Cayley graph on the group spanned by Γ with steps in Γ is bipartite: a vanishing sum is precisely a closed walk, and a graph is bipartite exactly when all its closed walks have even length.

Localize at the kernel of the resulting surjection to F₂. A valuation ring of C dominating this local domain exists by the valuation domination theorem (Stacks Project, Lemma 10.50.2, https://stacks.math.columbia.edu/tag/00IA). Its residue field has characteristic two; each g in Γ is a unit with residue 1, since g−1 lies in the maximal ideal. Hence any two displacements of the same Euclidean length have the same valuation and the same normalized leading residue. The disjoint two-color block argument above applies verbatim, using the displacements themselves. This proof does not require complex conjugation to preserve the chosen valuation. A configuration with n>2^R must consequently generate an odd relation among its realized rotations, even if the odd relation is not represented by a polygon inside A.

For example, if all equal-length rotations are powers of u and its negative, with u transcendental, the Laurent-polynomial ring admits the augmentation. If u is algebraic and P is its primitive minimal integral polynomial, the same criterion amounts to P(1) being even: by Gauss's lemma any integral Laurent-polynomial relation is a multiple of P after clearing negative powers. A root of unity of odd order greater than one generates a forbidden odd sum; a cyclic group of rotations of order a power of two admits the augmentation. There is no general assumption that Γ satisfies this parity criterion.

## Coordinate fields with a bipartite unit-distance graph

For every real subfield F whose unit-distance graph on F² is bipartite and every finite A contained in F², we obtain n≤2^R. The ratios of equally long nonzero displacements belong to F(i) and have norm one. Products, inverses and negatives preserve this property, so all elements of Γ are unit steps in F². Any odd vanishing sum of elements of Γ would give an odd closed walk in that bipartite graph. Apply the preceding theorem. The bound also holds over purely transcendental extensions F(t₁,…,t_m) by the finite rational-function specialization argument, since F contains Q and is dense in R.

Two explicit families follow. G. Eric Moorhouse, *On the Chromatic Numbers of Planes*, Theorem 7.1 (2010 preprint, https://ericmoorhouse.org/pub/chromatic.pdf), proves that the unit-distance graph is bipartite when F is any finite extension of Q of odd degree. Klaus G. Fischer, *Additive K-colorable extensions of the rational plane*, Discrete Mathematics 82 (1990), 181–195 (https://doi.org/10.1016/0012-365X(90)90324-B), supplies the same conclusion for F=Q(√N) when N is positive squarefree and is not congruent to 3 modulo 4. The logarithmic bound has no dependence on the odd field degree or on N. Thus a finite distance equality pattern with n>2^R cannot be realized over any real number field of odd degree.
