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
