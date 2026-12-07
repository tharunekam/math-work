# Exact maximal-host classification at density 1/h

For h≥2, a set H of positive integers of upper asymptotic density at least 1/h contains a globally maximal B_h set if and only if H is not contained in a single residue class modulo h. Thus adjoining just one out-of-class site to a host of critical density supported on one class always changes the answer.

For a given finite B_h seed F⊂H, the two earlier results give an extension if the density exceeds 1/h or if H is not eventually confined to one class modulo h. In the remaining case let b be its eventual class. The exact criterion is that F already contains an off-class point or that some off-class point e∈H can be adjoined to F preserving B_h. The entire statement concerns global maximality in the positive integers. Repeated summands are allowed.

## One off-class anchor suffices

Work along critical-density prefixes realizing the upper density. The symmetric difference between H and the full b-class has zero density along these prefixes, since the exceptional sites are finite. Thus for every fixed multiple g of h there are arbitrarily large y with y,y+g∈H.

Keep a fixed off-class point e in the seed, adjoining it first if necessary. For each x absent and still admissible, if x−b has order k<h in the residue group choose an arbitrarily large anchor a∈H in the b-class and use the original gap k(x−a). This is a multiple of h and the finite anchor lemma in *CriticalDensityMaximalHosts.md* applies. If instead x−b is a unit, take the unique 1≤k<h with k(x−b)≡e−b (mod h). Use the gap
```
g=kx−e−(k−1)a.
```
Here a is a fresh sufficiently large b-class anchor if k≥2 and is omitted entirely for k=1. The gap belongs to hℤ and is nonzero, taking a large in the first case and using x≠e in the second. Far sites y,y+g permanently exclude x by kx+y=e+(k−1)a+(y+g), of length k+1≤h.

For preservation, equal h-sums must use the same total j occurrences of the far pair. If their counts of y+g differ by m≠0 then |m|≤j and cancellation leaves mg=s a+σ, the difference of two length-(h−j) old sums. For k≥2 choose a large enough that every possibility with s≠−m(k−1) is excluded; all coefficients and old sums on F are finitely bounded independently of a. If k=1 put s=0. In the remaining case replacing a by x turns the old-sum difference into m(x−e). For m>0 append m copies of e to its left side and m copies of x to its right; for m<0 reverse sides first. The result is an equality of length h−j+|m|≤h on F∪{x}. The difference of the x counts is nonzero of magnitude |mk|. This contradicts admissibility. When m=0 the far pair cancels and B_h of the old set with its one optional sufficiently large anchor applies. Processing every x gives the global extension.

## No B_h set supported on one h-class is globally maximal

Choose its representative 0≤b<h and write A=b+hB with B a set of nonnegative integers. If x−b is a unit mod h, an equality on A∪{x} which uses different counts of x must use exactly h copies on one side and none on the other, by reduction mod h. Thus x can be adjoined unless x−b∈hB. We prove hB misses a positive lower proportion of all positive integers among the units modulo h. The bounded initial translation by b does not affect any density bound.

Write n=|B∩[0,N]|. Since all elements are nonnegative, h-sums in [0,N] use only these n sites. The raw signed-sum estimate for u=ceil(h/2), v=floor(h/2) is
```
(n)_h/(u!v!) ≤ hN+1,
```
where (n)_h counts ordered choices of h distinct sites. Form differences of disjoint sets of u and v sites. Equal differences give equal combined h-term multisets by B_h, and positive/negative multiplicities recover the disjoint sets uniquely. Their values lie in [−vN,uN]. In particular n=O_h(N^(1/h)) and the number of all unordered h-sums is ≤[h/binom(h,v)+o(1)]N. For h=5,6,7 this coefficient is respectively 1/2,3/10,1/5, strictly below φ(h)/h in each case. For h=8, binom(8,4)>8²; for h≥9 even binom(h,3)>h². Hence h/binom(h,v)<1/h≤φ(h)/h throughout h≥8.

For h=2k even there is a sharper elementary bound n^(2k)≤(k(k!)²+o(1))N. Let S be the set of sums of k distinct sites among the n. It has m=binom(n,k) values by B_h. For H₀=floor(εN), put r(t)=|{s∈S:0≤t−s<H₀}|. Cauchy gives (mH₀)²≤(kN+H₀+1)Σr(t)². The pairs of k-subsets which are disjoint give at most one ordered pair per signed difference by B_h. Their contributions to the squared sum are at most H₀² (the total triangular weight). At most O_h(n^(2k−1)) ordered pairs intersect and each has weight at most H₀. For fixed ε the error divided by H₀² tends to zero, by the raw estimate. First send N to infinity, then ε to zero. For h=4 the total four-sum coefficient is at most 2/binom(4,2)=1/3, below the unit density 1/2. For h=2 any odd sum uses an even and an odd site, so there are at most n²/4≤(1/4+o(1))N such values, below 1/2.

For h=3 use the same window on the ordered pair-sum multiset of all n² ordered pairs, repetitions allowed. For a fixed discrepancy d the ordered quadruples a+b−c−e=d with the two pairs having disjoint supports number at most 2n. After fixing a, the signed triple b−c−e=d−a determines b and the unordered pair {c,e}: equality of two such differences gives equal three-term multisets, and disjoint positive and negative supports recover them. The remaining quadruples, those sharing a coordinate across the two pairs, number at most 4n³ summed over all d. The same triangular-window expansion and Cauchy give
```
n⁴ H₀² ≤ (2N+H₀+1)(2n H₀²+4n³ H₀).
```
Since n=O(N^(1/3)), divide by nH₀², then let ε tend to zero. This yields limsup n³/N≤4.

Take the empirical residue law of the n sites mod 3. Its triple convolution has mass at least 1/4 on zero. Indeed, split off the uniform component of mass 3 times the smallest atom. Any term involving a uniform input is uniform. In the residual law on at most two residues, zero requires three equal residues and has probability p³+(1−p)³≥1/4. Consequently at most (3/4)n³ ordered triples have unit sum, and unordered triples with repeated indices contribute only O(n²) to the conversion factor. Thus at most (1/2+o(1))N of the 2N/3+O(1) unit labels up to N are in 3B. In particular every B₃ set in one class mod 3 has at least (1/6−o(1))N admissible positive one-site extensions up to N.

These estimates establish nonmaximality of every single-class set in every order h. A globally maximal extension of a given seed must therefore include an off-class point; each available such point must individually be admissible over that seed. Combined with the one-anchor construction this proves both classifications.

The finite bounds above use only elementary counting. Sharper finite coefficients for h=3,4 are given by E. P. White, *An optimal L² autoconvolution inequality*, Canadian Mathematical Bulletin 67 (2024), 108–121, doi:10.4153/S0008439523000565. The unrestricted Erdős 41 question about the counting liminf of arbitrary B₃ sets remains open here.
