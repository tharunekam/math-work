# Exact largest colliding modulus at every original radius r≥24

Let M(r) be the largest modulus n≥2 for which two distinct integral modular-group elements of signed word length at most r have the same image in the registered SL₂(ℤ/n). The extremal value is identical for the projective word metric. Write A=C₃, D=C₂ and E=C₄ where Cₐ=((a,1),(1,0)). For r=4k+t≥24,

| t | M(r) |
| --- | --- |
| 0 | tr(Aᵏ) |
| 1 | tr(E A^{k−1}) = tr(D³ A^{k−2}) |
| 2 | tr(D² A^{k−1}) |
| 3 | tr(D Aᵏ) |

At n=M(r) the shortest nontrivial principal relation in both metrics has **exactly length 2r**. Every integral sphere through r−1 injects and the radius-r sphere loses vertices. For all n>M(r) the entire radius-r integral ball injects. The first eight maximal levels, for r=24,…,31, are 1298,1658,2269,3098,4287,5476,7494,10232. In particular this is an exact, radius-by-radius upper envelope for the original congruence collisions.

## Reducing an extremizer to a small set of digit patterns

Let N(r) denote the tabulated candidate. The indicated positive digit pattern has cost Σ(a+1)=r, so it supplies a collision by the converse in geometry/continuant-level-criterion.md. The trials satisfy N(r)≥0.946αʳ, where α=((3+√13)/2)^(1/4). For the eight base cases r=16,…,23 the candidates are 119,152,208,284,393,502,687,938. The inequality follows by checking 1000 N(r)>946(13481/10000)ʳ and α<13481/10000. It propagates because N(r+8)=3N(r+4)+N(r), by A²=3A+I, and α⁸=3α⁴+1. Also α²⁴>1000.

Suppose n≥N(r) has a collision. Thus n>2r and α^{2r}+α^{−2r}+2<2n², since αʳ≥1000 and n≥0.946αʳ. The exact continuant criterion shows n=tr(X) for a positive product X of cost at most r. Its spectral radius is at least n−1≥0.945αʳ. On the other hand ||Cₐ||=λ(a)=(a+√(a²+4))/2. It follows that the cost is exactly r, because cost ≤r−1 would give ρ(X)≤α^{r−1}<0.945αʳ.

For each digit write wₐ=λ(a)/α^{a+1}, with w₃=1 and all wₐ≤1. The following five strict bounds are checked by integer arithmetic:

    w₁<0.945,  w₅<0.945,  w₂⁴<0.945,  w₄²<0.945,  w₂w₄<0.945.

For a≥5, wₐ decreases since λ(a+1)/λ(a)≤(a+1)/a<α. The stated inequalities use α>337/250 and upper rational bounds 1.619, 2.415, 4.237 and 5.193 on λ(1), λ(2), λ(4) and λ(5), respectively. Note that the bound on four digit-2 factors is strict even with these rational substitutions. Submultiplicativity now excludes any digit 1 or ≥5, four or more 2s, two or more 4s, or a 2 and a 4 together. Counting costs modulo four leaves precisely the possibilities listed in the table, apart from the arrangement of the 2s among 3s.

## Two and three 2s must cluster to maximize the trace

Write Pᵢ=(Aⁱ)₁₁ and Qᵢ=(Aⁱ)₁₂. Aⁱ has entries ((Pᵢ,Qᵢ),(Qᵢ,Pᵢ−3Qᵢ)). Here P₀=1, Q₀=0, Pᵢ≥3Qᵢ≥0, and Qᵢ>0 for i≥1. Let F=diag(1,0); then D=A−F.

With two 2s and i+j=m intervening 3s, expand tr(D Aⁱ D Aʲ). Its only gap-dependent term is PᵢPⱼ. The matrix product identity Pₘ=PᵢPⱼ+QᵢQⱼ gives the maximum exactly when i or j is zero. This produces tr(D² Aᵐ).

For three 2s with intervening gaps i,j,k≥0 of total m, expansion of tr(D Aⁱ D Aʲ D Aᵏ) has gap-dependent part

    Σ_cyclic Pᵢ P_{m−i+1} − PᵢPⱼPₖ.

Set S=PᵢQⱼQₖ+PⱼQₖQᵢ+PₖQᵢQⱼ and Q=QᵢQⱼQₖ. The clustered value tr(D³Aᵐ) minus the separated value is exactly **2S−4Q**. To verify this, use Q_{j+1}=Pⱼ. Thus P_{m+1}−PᵢP_{m−i+1}=QᵢP_{m−i}. Also Pₘ=PᵢPⱼPₖ+S−3Q and Qₘ=Σ QᵢPⱼPₖ−3S+10Q; these follow directly by multiplying the three displayed matrices. Substitution in the difference gives the formula. It is positive whenever at least two gaps are positive. Indeed if exactly two gaps are positive the remaining P₀ factor contributes positively to S and Q=0; if all are positive, S≥9Q. When at most one gap is positive the difference vanishes. This proves the clustering assertion.

In residue class 1 modulo four the two winners have the same trace. Both tr(D³Aʲ) and tr(E A^{j+1}) satisfy Xⱼ₊₂=3Xⱼ₊₁+Xⱼ with initial values 14 and 46. This equality concerns different digit patterns. The norm exclusions and clustering imply every colliding n≥N(r) satisfies n≤N(r). Thus N(r)=M(r).

Finally a principal relation of length at most 2r−1 at this maximal level would have spectral radius at most α^{2r−1}, whereas the congruence trace gives ρ≥M(r)²−3≥0.946²α^{2r}−3>α^{2r−1}. Parabolic and elliptic alternatives have already been excluded. The converse positive-word spelling gives length 2r, proving the exact systole.

The integer comparator geometry/largest_collision_level.js at a3f227ad530672bb0c9aacc048bbf21fc77377e4 covers the irrational bound substitutions, the eight bases, propagation identities, and an independent matrix expansion check of the three-gap formula. The full table through radius 150 is 8aa7724aa7ee9ddbb4881030aa5be75df4daf99e. The general argument uses the actual signed and projective congruence criteria proved at b9b98d6e4b9074fbb7701bb6cef156dc4fcc4c1d. This determines neither the whole later growth curve at a fixed level nor the still-open universal unimodality assertion.
