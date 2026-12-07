# Global maximality at the critical host density

Let h≥2 and let H be a set of positive integers of upper asymptotic density 1/h. Suppose H is not eventually contained in any single residue class modulo h. Every finite B_h set F₀⊂H extends to a subset A⊂H which is globally maximal among B_h subsets of the positive integers. Here B_h requires uniqueness of all h-term representations up to permutation, allowing repeated terms. Together with *SharpMaximalHostDensity.md*, this proves that every critical-density host failing the universal finite-seed extension property is eventually contained in a single h-class. The critical-endpoint assertion is a standalone extension result.

## A finite anchor lemma

Let F be a finite B_h set, x∉F and assume F∪{x} is B_h. Fix positive integers l₁,…,l_s with k=Σl_i<h. One may choose anchors a₁,…,a_s consecutively from any prescribed infinite sets of positive integers, each sufficiently large depending only on h,F,x and the preceding choices, so that, with
```
g=kx−Σl_i a_i,
```
the points of F, the anchors, and a pair y,y+g together form a B_h set for all sufficiently large y. The new set excludes x forever, because kx+y=Σl_i a_i+(y+g). All sites in this equation are distinct from x and g is nonzero.

Indeed, choosing the anchors sufficiently separated first gives a B_h extension by comparing their multiplicities in decreasing order of size. For the further pair, sufficiently far y forces the same total number j of its occurrences in any h-term equality. If the number of occurrences of y+g differs by m≠0, cancelling the y terms leaves
```
m(kx−Σl_i a_i)=Σs_i a_i+σ,
```
where the right is a difference of two equal-length (h−j)-term sums from F and the anchors. All m,s_i are bounded in magnitude by h and σ is bounded using h,F only. If any m l_i+s_i is nonzero, examine the last such index. At its selection the finite bounds on all smaller-index terms already existed, so the equation fails. If every coefficient vanishes, replace each anchor in those two sums by x. Their sum difference is Σs_i x+σ=0 and their x multiplicities differ by Σs_i=−mk≠0. This contradicts B_h of F∪{x}, using padding for sums shorter than h. Thus the two far-site multiplicities agree separately, and cancellation finishes the proof.

## Periods of a critical host

Take an increasing sequence of prefixes along which the density of H tends to δ=1/h, and extract a common subsequence along which the pair correlations
```
c(t)=lim_N |{y∈[1,N] : y,y+t∈H}|/N
```
exist for every t∈ℤ. Then G={t:c(t)=δ} is a subgroup of ℤ. The normalized size of the symmetric difference between H and H+t tends to 2(δ−c(t)); the triangle inequality and the bounded boundary error under any fixed translation give the subgroup claim.

Fix x which is currently absent and still B_h-admissible. If arbitrarily large a∈H have c(k(x−a))>0 for some 1≤k<h, the one-anchor instance of the lemma applies. Make a large enough for all h−1 choices of k, then take infinitely many pairs of the selected difference in H.

In the complementary case, every sufficiently large a∈H has c(i d)=0 for i=1,…,h−1 with d=a−x. The h translates H,H+d,…,H+(h−1)d are pairwise disjoint up to density-zero error and cover all positive integers up to the same error on these prefixes, since their densities sum to one. The translated family H+d,…,H+h d has the same property. Subtracting the shared h−1 sets shows that H and H+h d have symmetric difference of density zero. Hence hd∈G while i d∉G for 1≤i<h. Since a is arbitrarily large, G contains a nonzero integer. Write G=qℤ. Every sufficiently large occupied residue a−x has exact order h in ℤ/qℤ, so h divides q.

Suppose two distinct residues r₁,r₂ of a−x occur infinitely often. Both generate the unique subgroup of order h in the cyclic quotient. Hence r₂=j r₁ for some 2≤j≤h−1. Choose one sufficiently large anchor of each type. Give them weights h−j and 1 respectively. The weight total is h−j+1≤h−1, and their weighted residue sum vanishes. The gap g in the finite lemma therefore belongs to G. As c(g)=δ>0, there are arbitrarily distant admissible pairs inside H. This again blocks x.

If just one residue occurs infinitely often then H is eventually contained in one class modulo q. Its upper density 1/h forces q≤h. Since h divides q, q=h. This contradicts the hypothesis on H. The same conclusion handles h=2 directly, where the cyclic subgroup of order two has just one generator.

Beginning with F₀, examine every positive integer x in order. For an absent admissible x, use the preceding finite construction, always taking new vertices in H. Inadmissibility persists under extension, and every finite equality in the union lies in a finite stage. Thus the union is B_h and globally maximal. The eventual single-class obstruction is necessary for failure; the argument does not classify individual hosts inside that exceptional family.
