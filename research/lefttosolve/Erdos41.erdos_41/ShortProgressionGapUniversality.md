# Every short progression-gap profile at every prescribed stride

Let A be an integer B₃ set, using unique unordered triples with repetitions. For positive M,H write
```
D(A;M,H)={1≤d≤H : some x,x+Md belong to A}.
```
Every such d is realized by a unique pair. For every finite or infinite A, the short progression-edges split into a matching with a sum-free set of labels plus o(H) other edges as H→∞, uniformly in M and A. Here sum-free means that no two (possibly equal) labels sum to a third. Apply *SmallDoublingGapMatchings.md* to S={Md:−H≤d≤H}. Three signed edges in a matching cannot make the triangle required by an additive relation on three positive labels. For |A|=n the matching has at most ⌊n/2⌋ edges.

The converse has no exceptional labels. Fix **any** positive integers n,H,M, and any positive sum-free subset D of [1,H] with 2|D|≤n. There is an ordinary n-site integer B₃ row A with D(A;M,H)=D, in which these edges form a matching, of diameter at most
```
C[(H+n)³+M(H+n)].
```
In particular for H comparable to n, prescribed strides all the way from 1 to n² admit cubic-diameter rows. For M≥n² the construction has width O(Mn), necessary when max D is comparable to n. This classifies the short labelled spectra, in normalized symmetric-difference distance at scale H, throughout the critical range and supplies exact examples for every target spectrum.

## Construction and direct recovery

Write k=|D|. Take the parameters ±d for d∈D and n−2k extra, distinct positive singleton parameters from [2H+1,2H+n]. Let L=2H+n. Distinct parameters remain distinct in a prime field of order p with 3L<p≪L. No triple of parameters, with repetitions allowed, sums to zero modulo p. Indeed a triple using only opposite sheets of D could do so only by a forbidden sum in D; the absolute sum is less than p. A triple using a positive singleton cannot vanish since even two negative parameters have total absolute size at most 2H.

Let B=4p and F(d)=[d⁴]ₚ+B[d²]ₚ on positive absolute parameters d. Set e(d)=(L+d) modulo 2 and U(d)=4F(d)+e(d). Distinct d have distinct squares because 0<d≤L<p/3. Thus their U's are different. Take an integer T coprime to M with T>max(3(L+1),H+L+1), T=O(L+√M). To get it, take two different Bertrand primes above both that lower bound and √M and below four times their maximum (rounding up); at most one divides M. Put
```
q(y)=(L+y+e(|y|))/2,       a(y)=T U(|y|)+M q(y).
```
The q's are integers in [0,L+1]. In equality of three a-sums, reduction modulo T recovers the sum of q: multiplication by M is invertible and each q-sum is in [0,T). Now the U-sums agree and division by four recovers the F-sums and the e-sums. The e-sums and q-sums give the same sum of y on both sides. Division by B in the F-sums recovers the square and fourth power sums modulo p. In odd characteristic p>3, a triple with nonzero first moment is uniquely determined by its first, second and fourth moments. Explicitly the first two give e₁,e₂, and the fourth is e₁⁴−4e₁²e₂+2e₂²+4e₁e₃, so the nonzero coefficient of e₃ recovers the final elementary symmetric polynomial. Thus the parameter multisets agree, proving ordinary B₃; equality of any individual sites follows by repeating them.

The two sites of a double fibre differ by exactly Md. If two sites with different absolute parameters were separated by a multiple of M, the difference of their U's would be a nonzero multiple of M by coprimality. Their absolute physical difference divided by M would be at least T−(L+1)>H. This excludes every unintended short progression-edge. Finally F=O(L²), so the diameter is O((L+√M)L²+ML)=O(L³+ML), by 2L²√M≤L³+ML.

## Sharp interval expansion and its two regimes

For every n-site B₃ row and Iₘ={1,…,m}, with m≥1, one has the all-finite bound
```
|A+Iₘ| ≥ nm−⌊m²/4⌋ .
```
Indeed sort A. The positive differences of consecutive sites are globally distinct and sum-free: a Schur relation among their oriented edges would make a triangle in the path on sorted sites. If g₁<…<gₖ are the consecutive gaps less than m, then gᵢ≥2i−1, since a positive sum-free subset of [1,gᵢ] has size at most ⌊(gᵢ+1)/2⌋ by reflection in its maximum. Hence Σgᵢ≥k². The sorted intervals give the exact identity
```
|A+Iₘ| = nm−Σ_{i≤k}(m−gᵢ) ≥ nm−k(m−k).
```
Maximizing the last loss over integers yields the bound. It is attained exactly whenever n≥2⌊m/2⌋: prescribe the ⌊m/2⌋ odd gaps starting at 1 in the construction above with stride 1 and H=m; all smaller gaps are precisely those matching edges. Each must be consecutive since an intervening site would generate two more short edges sharing an endpoint.

More generally for n,m→∞ with m/n→λ in (0,∞), the sharp lower limit of |A+Iₘ|/(nm), over all B₃ rows, is
```
1−λ/4              for 0<λ≤1,
1/2+1/(4λ)         for λ≥1.
```
The short-gap matching theorem bounds k by n/2+o(m); the sum-free bound gives k≤m/2+O(1). Substitution in k(m−k), increasing up to m/2, proves both inequalities. For sharpness use k=min(⌊n/2⌋,⌊m/2⌋) and the first k positive odd labels. The construction gives exactly nm−k(m−k), with diameter comparable to n³ when the ratio tends to a positive finite λ. The matching lower diameter follows from the distinct B₃ sums.

The same bounds and sharpness hold for the translated progression M Iₘ at every prescribed stride M, since the exact sorted-interval identity applies separately on each residue class modulo M. The union of consecutive-edge paths from all classes is a forest, and all their positive quotient gaps form one globally sum-free set. The sharp examples above have critical diameter for all M≤C n² if m/n remains bounded. The quantitative statements here concern arbitrary finite rows; no argument here ensures compatibility of the extremizers across growing prefixes of one infinite row.
