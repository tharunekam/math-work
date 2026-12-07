# Recovering long B₃ site gaps from their difference histogram

Let A be a finite integer B₃ set of n≥3 sites, L=max A−min A, and Δ={a−b:a,b∈A,a≠b}, with both signs retained. Write R(d)=#{(u,v)∈Δ²:u−v=d}. Each directed gap has one ordered pair of endpoints by B₂ uniqueness.

**Exact inverse.** At every d∈Δ, R(d)=2(n−2). At every nonzero d outside Δ,

    (2L+|d|) R(d) ≤ 4Ln.

Consequently, whenever (n−2)|d|>4L, the histogram threshold R(d)≥2(n−2) is equivalent to d∈Δ. This detects genuine displacements above order n² in cubic-span sets, with an order-n separation between true and false displacements of macroscopic length. No frequency averaging enters the finite conclusion.

## Counting the two cases

Write d=b−a with a,b∈A distinct. If (x−y)−(z−w)=d, B₃ applied to x+w+a=y+z+b implies either x=z or y=w; this is the two-edge conclusion of `DifferenceGraph.share_endpoint`. In the first case the directed-gap uniqueness forces w=b,y=a, and in the second it forces x=b,z=a. The free common site is any site other than a,b. Both constructions give legal inputs in Δ and are disjoint, giving 2(n−2). The Lean leaf `GapPalmEndpoint.iff_common` proves the exact two-way endpoint description.

Now suppose d>0 and d∉Δ. Translate A into [0,L]. The ordered four-slot records x+w−y−z=d automatically have both positive slots disjoint from both negative slots: any equality across signs would make d an actual gap. Thus each record gives one pair in Δ², and each such pair recovers its unique four slots. With one positive slot x fixed, the remaining equation y+z−w=x−d has at most two ordered completions: B₃ determines the unordered pair y,z and the separate w. The same bound applies to each of the four coordinates. This remains valid for x=w or y=z, including both coincidences simultaneously.

Charge a record x+w−y−z=d the amount x+w+(L−y)+(L−z)=2L+d. Across all records each site's individual coordinate occurs at most twice. The four individual coordinate charges summed over A are bounded in total by 2∑[x+x+(L−x)+(L−x)]=4Ln. This proves the inequality. Symmetry handles negative d. The pinned Lean `GapPalmEnvelope.nongap` proves this multiplied inequality even for every duplicate-free sublist of the entire displacement fiber. It uses the checked primitive coordinate degree result from `finite-packing/PrimitiveQuadFibres.lean`.

The same charge also locates possible false positives arithmetically. If k=2n−R(d), the first positive and first negative slots both leave exactly k missing units of site capacity, with each site's missing capacity in {0,1,2}. Write the corresponding multisets M₊,M₋. Swapping the two positions of each sign gives R(d)d=2(sum M₋−sum M₊). Thus a displacement with a deficit of at most four units must satisfy a signed equation on at most eight sites, with the indicated multiplicities. Short aliases actually occur: the ten-site row in `AntipodalTen.lean` has no unit gap and R(1)=16=2(n−2). Its four unit-discrepancy unordered pair exchanges have two unequal slots on each side. The threshold consequently needs a length or extra arithmetic condition.

## Simultaneous cohorts and nested prefixes

Partition A into any number of colors with cardinalities n_i. Put Δ_ij={x−y≠0:x∈A_i,y∈A_j}. If d=b−a has endpoint colors β,α, let f_j=n_j−1_(j=α)−1_(j=β). Then the exact number of (u,v)∈Δ_ij×Δ_kl with u−v=d is

    1_(i=β,k=α,j=l) f_j + 1_(j=α,l=β,i=k) f_i.

These are the free common tail and head above, respectively. The formula applies to every collection of nested prefix cutoffs by coloring consecutive rank cohorts. In particular at an earlier gap a later-only proper gap process has exactly zero self-overlap. The common later heads/tails produce exactly 2 times the number of later sites through the mixed old–late channels. This is the joint two-point condition suppressed by recording only one-point signed occupancies.

For disjoint cohorts U,B, all labels u+v−w, u∈U, v≠w∈B, are distinct and avoid 2B−B. A second representation cross-adds to a B₃ equality; its unique positive U site and its uncancelled B pair are recovered. The holes occur on the n-site mean scale per single anchor u for an n-site cubic-span B. Counting them again as independent losses at every cutoff would count the same mixed source records. The color formula specifies the complete transport at each genuine gap.

## Consequences for coherent Fourier energy

Consider any n-site B₃ array in [0,Dn³], D fixed, and a weak limit μ of n⁻¹∑δ_(a/n³). Its mass is one. Write ν=μ*μ̃. The discrete measures n⁻²∑_(g∈Δ)δ_(g/n³) converge to ν, because the omitted diagonal has total mass 1/n. Their self-difference convolution has coefficients R(d)/n⁴. Its zero atom has mass (n−1)/n³. The at most n(n−1) other exceptional d∈Δ each contribute ≤2n/n⁴. Their aggregate vanishes. On the remaining grid points the finite envelope bounds the density relative to mesh n⁻³ by

    4D/(2D+|d|/n³).

Testing against nonnegative continuous functions yields ν*ν̃ ≤[4D/(2D+|r|)]dr. Heat smoothing at zero, or a positive approximate identity and Plancherel, gives ν an L² density with norm squared ≤2: if φ_ε is a nonnegative symmetric Gaussian approximate identity then ||ν*φ_ε||²₂=(ν*ν̃*φ_ε*φ_ε)(0)≤2. Consequently the correlation C(r)=∫ν(x)ν(x+r)dx is continuous, agrees with this convolution, and satisfies the same upper at every r.

There is also a support-only bound at each r≠0. On almost every line fiber modulo |r| the function ν on [−D,D] has at most m=ceil(2D/|r|) adjacent entries. The largest eigenvalue of the tridiagonal matrix with entries 1/2 on the two neighboring diagonals is cos(π/(m+1)), as seen from its discrete sine eigenvectors. Integrating the finite chain inequality gives C(r)≤cos(π/(m+1))C(0). In contrast every sequence of actual gaps d_n with d_n/n³→r has R(d_n)/n→2. Such comparison concerns a sample conditioned on a realized gap; its sampling measure is invisible in the unconditional Riemann sums above.

With Fourier transform using e^(−2πiξx), the coherent sixth energy ∫|μ̂(ξ)|⁶dξ equals ∫C(r)dν(r). This follows by Fourier inversion of C, whose transform |ν̂|² is integrable, and ν̂=|μ̂|². Since ν is supported on [−D,D], the linear envelope gives

    ∫|μ̂|⁶ ≤ 2 − (2/(3D)) E|X−Y|

for independent X,Y∼μ. Elementary three-sum packing gives μ(I)≤(18|I|)^(1/3) on every interval. Indeed the m sites in an interval of integer diameter H yield binom(m+2,3) distinct sums in a range of length 3H. Thus P(|X−Y|≤t)≤(36t)^(1/3), uniformly in the first site, and integration from t=0 to 1/36 gives E|X−Y|≥1/144. This proves ∫|μ̂|⁶≤2−1/(216D) directly. The branch result `EndpointDiameter.finite` gives (m−1)³<4H for m≥2 after translating the local row, so μ(I)≤(4|I|)^(1/3). The same calculation with 8 in place of 36 gives E|X−Y|≥1/32 and

    ∫|μ̂|⁶ ≤ 2 − 1/(48D).

These estimates hold for individual physical weak limits, with no stationarity assumption. The finite-through-continuum analytic steps here are mathematical arguments; the two named Lean leaves certify the finite combinatorial inputs.

## Consistency at a single scale

Full Bose–Chowla q-site rows represented by least residues in [0,q³−2] satisfy all the finite inverse and marked identities for every choice of colors. Their vertex measures at scale q³ converge to the uniform law on [0,1] by the degree-three Katz character estimate ≤2√q for each nontrivial Fourier mode (see `PolynomialBoseFeedbackGraft.md`). For that limit ν(x)=(1−|x|)₊ and C(r)=(4−6r²+3|r|³)/6 for |r|≤1. Even a factor-three excess at all genuine gaps versus the smoothed mean is therefore compatible with true finite B₃ rows. This does not supply a nested infinite cubic-bounded row. A contradiction for all coefficients needs additional control connecting narrow prefixes to the later cohorts beyond these exact transport identities.

The accompanying `verify_gap_palm_envelope.js` exhausts all normalized B₃ subsets of [0,24] of size at least three, directly counts the marked histogram, checks the ten-site alias, and constructs seven finite-field integer rows from scratch.

