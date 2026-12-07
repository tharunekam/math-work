# Distinct representatives for independently placed blocks of integer multiples

For every fixed (0<γ<1) there is a constant (C_γ) with the following property. Let n be positive. For each member d of any subset of {1,…,n}, prescribe an arbitrary integer j_d. The rows

    S_d = {d(j_d+i) : 0 ≤ i < k}

admit distinct representatives whenever

    k ≥ C_γ [n/(log(2n))^γ]^(1/3).                              (1)

The multiplier intervals may lie arbitrarily far apart and may include negative integers. A common translation of the entire family preserves the assertion. The proof uses that all the unshifted rows consist of actual multiples.

We use the uniform small-prime tail and averaged congruence estimate from the pinned [inverse logarithm manuscript](https://github.com/tharunekam/math-work/blob/01f603782365361bb86d7b77031dd2e905c38313/research/math-fleet/workers/w9061559/erdos711/unrestricted-upper/InverseLogarithmicGain.md), in particular its Sections 2 and 4. We also use the variable-density inequalities for arbitrarily placed APs in the [sparse-period note](https://github.com/tharunekam/math-work/blob/01f603782365361bb86d7b77031dd2e905c38313/research/math-fleet/workers/w9061559/erdos711/unrestricted-upper/SparsePeriodSets.md) and the [unrestricted folding note](https://github.com/tharunekam/math-work/blob/01f603782365361bb86d7b77031dd2e905c38313/research/math-fleet/workers/w9061559/erdos711/unrestricted-upper/UnboundedProgressionExpansion.md). The marked folding and recovery of the original site from its left row are proved below.

## A band which would witness a failed matching

Fix γ<θ<a<1. It suffices to consider large n and a common even length L of order ([n/(log n)^γ]^{1/3}), obtained by truncating the prescribed rows. The bounded values of n in (1) follow by increasing (C_γ), since length at least n suffices.

If Hall fails, there is a nonempty subfamily of more than s rows whose union A has s sites. Apply the unrestricted-placement inequality to the rows in this subfamily whose periods are at most (x_0=n/(log n)^4). Their number is at most

    C s [ √x₀/L^(3/2) + x₀^(1/3)/L ] = o(s).

There are O(log log n) dyadic upper endpoints X above x₀ and at most 2n. Include the band meeting the cutoff, with upper endpoint at least x₀. One of these bands has r rows from the subfamily with r ≫ s/log log n. Write ρ=r/X and σ=max(1,s/r), so σ ≪ 1+log log n. We have (X^{3/10}≤L≤X^{2/5}) for large n. Also (L³ ≫ X/(log(2X))^γ). Fixed constants in this argument can be chosen uniformly in n.

If ρ<(log X)^(−θ), the variable-density sparse bound gives either L≪σ or

    L³ ≪ σ³ r exp(C Φ(X/r)),     Φ(w)=log w/log log w

with Φ bounded for small w. Indeed the common two-layer fold gives size at most 2s, and the inequality for α=r/(folded size) gives L³ ≪ r exp(CΦ)(α^(−2)+α^(−3)) when αL is sufficiently large. Choose ε>0 so θ(1−ε)>γ. Since exp(CΦ(y))≪ε y^ε, the right side is (o(X/(log X)^γ)), a contradiction. We can thus suppose ρ≥(log X)^(−θ).

## Paths and marks in the original rows

Let P be the odd primes up to Y=exp((log X)^a), λ=Σ_{p∈P}1/p=a log log X+O(1) and ω(v)=#{p∈P:p divides v}. Choose θ/a<κ<1. The uniform sieve estimate gives fixed η>0 and T>1 such that on every interval of M≥X^(3/10) consecutive integers the count outside ηλ≤ω≤Tλ is (O(M exp(−κλ))+X^{o(1)}). All asymptotics allow dependence on the fixed parameters γ,θ,a. At v=0 the prime count can be large, and the same interval estimate includes this site.

Discard the o(r) periods outside the typical range and call the remaining set D. On each retained row all but o(L) multipliers have ω≤Tλ, so all but o(rL) incidences have ω(u)≤2Tλ. Put H=L/(Kσ), for a sufficiently large fixed K, and call an original site high if its D-degree is at least H. At most sH≤rL/K incidences are low. We have H→∞.

At a typical high site u of degree h, the h supports P∩{p:p|e} of rows through u lie inside the support of u and each has size at least ηλ. The sum of their pairwise intersection sizes, ordered and including the diagonal, is at least (h²η²λ/(2T)) by Cauchy–Schwarz. Each overlap is at most Tλ. Thus there are fixed constants β,b,c>0, depending only on η,T, such that at least βh choices of middle e have at least bh different partners d≠e at u sharing ≥cλ marked primes with e. This follows by first discarding pairs of intersection size less than η²λ/(4T), and then rows whose partner count is less than half the resulting average fraction. Removing the diagonal costs h pairs, negligible relative to h² since H→∞.

There are ≫rL such good middle incidences (e,u). For each choose w≠u of the same index parity on S_e, and let x=(u+w)/2. Requiring x and w to be high leaves ≫rL² triples. Before this requirement each good incidence has at least L/2−1 choices. Each low incidence, in either of its two roles, rules out at most L choices. Taking K sufficiently large makes these costs smaller than the initial fixed positive fraction.

For distinct original sites u,w put R(u,w)=#{e∈D : u,w∈S_e} and put A₀=r⁻¹ Σ_{e∈D} σ₋₁(e). Independently of all starts,

    Σ_{u≠w} R(u,w)² ≪ r L² A₀.                                  (2)

The first moment is |D|L(L−1). The factorial second moment counts ordered pairs of distinct common sites on two distinct rows. The difference of two common sites is divisible by lcm(e,f), and the intersection lies in one row of diameter <XL. Its contribution is at most 2(XL/lcm(e,f))², including empty and singleton intersections. Since e,f>X/2, this is ≪(L/X)² gcd(e,f)². Summing over f≤X gives Σ_f gcd(e,f)²≤Σ_{b|e} b²⌊X/b⌋≤X² σ₋₁(e). This proves (2) even when the rows are very far apart. Reversing the divisor sum gives A₀≪1+log(1/ρ) and A₀ is bounded below by a positive constant.

Discard triples having R(u,w)>B for B a sufficiently large fixed multiple of A₀. A discarded (u,w) accounts for at most R(u,w) choices of middle label, so (2) bounds the loss by O(rL² A₀/B). A fixed positive fraction of rL² triples survives. Each surviving triple has at least bh≥bH eligible left rows d. Every resulting path has at least

    N = binom(floor(cλ),t),          t=ceil(5λ/log λ)

marks q, the products of t different shared odd primes. For sufficiently large X one has t<cλ/2 and q≤Y^t=X^{o(1)}. Each q divides d,e,u,x,w since x lies on the original e-row. Thus the total number of marked paths is ≫ r L³ N/σ. The original multiplicity test took place before marks were counted.

## One fold for each mark

For each q separately choose (M=q⌈(XL+1)/q⌉). Then (XL<M≤2XL) for large X. For each original row write its integer starting site (a_e=M b_e + a'_e) with (0≤a'_e<M). Its primary copy is (S'_e=S_e-M b_e), contained in [0,2M). The diameter of any row is less than M, so distinct translates of the same primary row by multiples of M are disjoint.

Send the middle row e of a marked path to its primary copy and move the three sites by (-M b_e) to (u',x',w'). Incidence at the left row d survives on a unique copy (S'_d+jM), j∈{−1,0,1}. Indeed the point selected in the primary d-row and u' both lie in [0,2M) and agree modulo M. The map to the labelled folded data is injective: once e and u',w' are specified, their original positions are u'+Mb_e and w'+Mb_e. The original d and q are retained as labels. The transformed midpoint relation holds over the integers. Every required divisibility by q survives since q|M.

Use all three copies per row to define folded degrees on [0,2M). Each image of an original high site is high at the same threshold H: for each original row through the site exactly one of its three copies contains the image. Distinct original labels remain distinct. Let V_q be these folded high sites, allowing all sites in [0,2M) with folded degree at least H.

## Recovering original sites from the left label

For fixed q,d and a folded endpoint pair x′,w′, put u′=2x′−w′. Every original preimage has its left junction u on the known original row S_d, with u≡u′ modulo M. Since that row has diameter <M, there is at most one such original integer u. Its value also determines the original w through

    w = u + (w′−u′).

The difference stays exact because the entire middle row underwent a single translation. Thus all preimages share the same two **original** sites u,w, including preimages whose middle rows have different translate labels. Every retained middle label e contains those two original sites, and R(u,w)≤B by the original triple test. The data (q,d,x′,w′) have at most B preimages. Once e is given, the original labelled path is fully specified. The argument applies even when new rows in the fold pass through both u′ and w′.

## Folded endpoint energy

For folded high sites put (M_{d,q}(b)=#{z∈V_q : z≡b modulo d}) and

    E_q = Σ_{d∈D, q|d} Σ_{b mod d, q|b} M_{d,q}(b)².

For fixed q,d and a fixed left copy with start a′, every image satisfies (w'≡2x'−a' modulo d). Here (q|a') because the original d-row consists of multiples of d, q|d, and q|M. The map (b↦2b−a') preserves residue classes divisible by q and has fibres of size at most two. Cauchy–Schwarz bounds the number of eligible endpoint pairs by (√2 Σ_{q|b} M_{d,q}(b)²). There are at most three left copies per d. The left-label recovery just proved therefore gives

    r L³ N/σ ≪ B Σ_q E_q.                                      (4)

The uniform endpoint estimate in Section 4 of the pinned inverse logarithm manuscript gives

    E_q ≪ (Kσ)² X² τ(q)² [1/q² + log³(2L)/L].                   (5)

Here are the changes needed to apply it. The interval [0,2M) has length ≤4XL, so the complementary quotient k=|z−v|/d is at most 8L. The box count is unchanged up to absolute constants on replacing 2L by 8L. We have X/q≫8L. All three choices of copy per endpoint can be expanded separately, giving a factor at most nine. Fixed q-specific translations, arbitrary starts after folding, and rectangles whose lengths and starting points vary with both slopes are covered by the absolute interval-sum bounds. Endpoint degrees give the multiplier (H^{-2}=(Kσ/L)^2) in the off-diagonal estimate. For the diagonal, the number of high sites divisible by q is at most (3H⁻¹ Σ_{e≤X}(1+L gcd(e,q)/q)). Multiplication by the at most X/q outer periods gives (O(KσX²[1/(qL)+τ(q)/q²])), covered by (5) since Kσ≥1.

## Saving and contradiction

For t-prime squarefree q, τ(q)²=4^t and (Σ_q q⁻² ≤ (Σ_p p⁻²)^t/t!). There are at most (Y^t=X^{o(1)}) marks. The error in (5) summed over them is (O((Kσ)^2 X² X^{-3/10+o(1)})). Since (N≥(cλ/3)^t/t!), (4)–(5) and B≪A₀ yield

    L³ ≪ σ³ A₀ X ρ^(−1) [ (C₂/λ)^t + X^(−3/10+o(1)) ].

The bracket is (O(exp(−4λ))). We also have ρ^(−1)≤(log X)^θ, (A_0≪1+log(1/ρ)), and σ≪1+log log n. Hence (L³=o(X/(log X)^γ)), since (4a>θ+γ). This contradicts the lower bound on L from the chosen row length. Hall's theorem proves (1).

The accompanying finite verifier checks left-label decoding, positive and negative placements, high-site images, three-copy congruence bounds and ordered collision identities on concrete examples. It also measures additional collisions created by the fold. The asymptotic result currently has a written proof.
