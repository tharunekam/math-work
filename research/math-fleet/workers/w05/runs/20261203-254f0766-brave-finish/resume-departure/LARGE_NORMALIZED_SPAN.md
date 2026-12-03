# Candidate paper theorem on the normalized span of the first departure

Independent review requested. This is a paper proof, not a kernel-checked result. Even if correct it does not solve the root. The remaining bounded span k−v₂(r) still permits arbitrarily large k and arbitrarily many low binary positions.

**Claim.** There is an absolute integer S₁ such that every system under the root assumptions with first nonbinary denomination A=2^k+r, 0<r<2^k, has k−v₂(r)<S₁.

Write B=2^k. Use the forward pair-tail bound and the complementary grid bound in COMPLEMENT_GRID.md, the carry lemma in FIRST_TIE_SPAN.md, the single-step lemma in RANK_STEP.md, the fractional descent and aligned-center bounds in LOCAL_DESCENT.md, and the existing positive-difference multiplicity bound two. Here all primary physical counting windows end strictly before 2A.

## A uniform family of allowed heights

All logarithms in this proof are natural unless specified. Take c=10^-4, δ=τ=10^-10, γ=10^-13, ε=τ/log(2/γ) and H*=3/8. Choose a sufficiently large absolute integer S* as specified below. Define, on positive real s,

    η(s)=min(H*,max(0, ε log(s/S*))),     G(s)=s η(s).

G is nondecreasing, nonnegative and 1-Lipschitz, since its derivative where unclipped is η(s)+ε<1. Also η(s)−η(l)≤ε log(s/l) whenever 0<l≤s.

A state is an actual bound f(N+tQ)≤h for all t≥0, where Q≥1 is a power of two dividing B, s=log₂(B/Q) and 1≤h≤G(s). We need N≥A; the proof below tracks the needed upper bound separately. Necessarily s>S*. At any fixed h a same-height transfer strictly decreases Q, hence increases s. When a transfer lowers height, it never returns to an earlier height. Thus each pair (h,s) in any chain occurs at most once.

## What a state pays to travel

Inspect T=ceil(2^s/s^4) consecutive sites starting at N. Their physical width is at most B(s^-4+2^-s). If a nonbinary optimum at one of these sites includes a fractional digit <Q, LOCAL_DESCENT gives another state with h'≤h, scale Q', and start at most

    N+B(s^-4+2^-s+2^{h−s}).

Its geometric descent bound yields s'−h'≥s−h+1. If s'≥s then h'≤h≤G(s') by monotonicity. If s'<s, then h'≤h−(s−s')−1≤G(s') by the Lipschitz bound. Thus the invariant h'≤G(s') is preserved. The new start is at least A because its fixed multiset contains a nonbinary denomination.

If no fractional optimum occurs, every active nonbinary center is in one residue modulo Q. Write K for their number. The aligned-center bounds give

    T ≤ 4 V(s,h)+2 K V(s,h−1),      K ≤ 4·2^{s/2}+1,

where V(s,j)=sum_{i=0}^j binom(s,i). Constant factors are deliberately loose.

For λ=h/s≤1/20, these are incompatible for all sufficiently large s: V(s,h)≤exp(s H(λ)) with H(x)=−x log x−(1−x)log(1−x) and H(1/20)<(log2)/2. This comparison is uniform in the real ratio λ. It proves a contradiction or the preceding fractional transfer in this case.

## A larger binary shell for 1/20≤λ≤3/8

Let θ=1−c. Order the s grid positions from most to least significant, starting at physical B/2 and ending at Q. Put d0=floor(γs), d1=floor(θs). The first d0 positions will be unused. Choose masks with exactly u=floor((λ−τ)(d1−d0)) digits among the next d1−d0 positions, and exactly r−u among the last s−d1 positions, where r=ceil((λ+δ)s). Within the middle block retain masks for which each prefix of length l has at most ul/(d1−d0) digits. Each cyclic orbit contains at least one such mask, by starting after a maximum of the partial sums of the centered increments, so the cost factor is at most s. Denote this family by F.

Two facts hold uniformly for large s.

1. For every mask of F and every integer 1≤l≤d1, its occupancy of the first l most significant positions is at most G(l). This is immediate up to d0. For larger l the ballot restriction bounds occupancy by (λ−τ)l and l≥γs/2. Then η(l)≥η(s)−ε log(2/γ)≥λ−τ.
2. There is an absolute κ>0 such that |F|≥exp(s(H(λ)+κ)). Here is an explicit estimate, with rounding errors o(s) uniform in λ. Put a=θ−γ and b=c, and let x=λ−τ and y=(λ+δ−ax)/b. Thus y−λ=(δ+γλ+aτ)/b lies between 0 and 2.01·10^-6. Both x,y are in [.049,.376]. On that interval H''≥−22. Taylor lower bounds at λ give

       aH(x)+bH(y)−H(λ)
          ≥ −γ H(λ)+(δ+γλ)H'(λ)−11(aτ²+b(y−λ)²)
          > 0.4 δ.

   Indeed H'(λ)≥log(5/3)>0.51, H(λ)≤log2, and 11 b (2.01·10^-6)^2<4.5·10^-15. Normalized logarithms of the two binomial coefficients converge to aH(x) and bH(y) uniformly here; e.g. (n+1)^−1 exp(nH(j/n)) ≤ binom(n,j) ≤ exp(nH(j/n)). The cyclic factor costs at most log(s). Taking κ=0.2δ works for all sufficiently large s.

Each pair (C,U) of an aligned center and an F mask gives target y=C+sum U, all in the same Q-grid in [A,2A+B). There are at most 4·2^s+1 such targets. Because H(3/8)<log2 uniformly bounds the binary-only term relative to T, the true coverage inequality forces

    K ≥ T/(4V(s,h−1))

for all sufficiently large s. The lower bound on |F| now implies some y has M≥10000 distinct incident masks, since the average is ≥exp(κs)/(O(s^4)), uniformly in λ. This statement compares all centers (including earlier ones), not just those in the test interval.

The Cauchy–Schwarz intersection bound of LOCAL_DESCENT gives a pair U,V with intersection of size ≥r²/s−s/(M−1). Since λ≥1/20 this is ≥0.0023s for all large s. After canceling their intersection the two different center-plus-mask representations each have d=r−|U∩V|≤h−0.002s digits (for large s). They cannot both be shortest, so apply RANK_STEP by deletion of least digits to one failed side. It gives another ray of height h'≤d<h starting at most at y. Its grid Q' is the least surviving digit. Its fixed center is nonbinary and hence N'≥A. If l=s'=log₂(B/Q'), all its h' digits belong to the first l positions of one of the original masks. If l≤d1, then h'≤G(l) by property 1. If l>d1, Lipschitz continuity gives G(l)≥G(s)−(cs+1)≥h−cs−1≥h'. This preserves the invariant without assuming that the signed expansion is dense on all binary positions.

Every center is at most the last inspected point. The d0 forced empty top positions mean its fake-mask shift is less than 2^(−d0) B. The new start is therefore at most N+B(s^-4+2^-s+2^(1−γs)). The artificial equality itself could be above the real test interval; the monotone travel bound accounts for that.

## Uniform physical room and impossibility of all such states

Choose S* so large that all the preceding uniform estimates hold for s>S*, γs≥2 there, and

    sum_{integer s>S*} s·(s^-4+2^-s+2^(-5s/8)+2^(1−γs)) < 1/8.

The comparisons determining S* depend only on the fixed numerical constants, not on S* through η: the entropy bounds used only λ∈[1/20,3/8] and the ratio estimate for η(s)−η(l), which is uniform in S*. The displayed sum converges before this threshold choice. Along a descent chain there are at most s states for each s. Since h≤3s/8, the sum bounds all start advances as well as the entire width of the last inspected interval (use that stage's width part of its increment). All tests therefore stay below 2A from a start at most 2A−B/4. Each transfer strictly decreases the lexicographic pair (h,v₂(Q)) in the nonnegative integers, so a chain cannot be infinite. At its endpoint the true and fake counts, or the sparse count, contradict the alleged state.

## Producing such a start at all sufficiently large normalized spans

Take s0=k−v₂(r), Q0=lowbit(r), w=wt(r), and P the least power of two exceeding r. If w≤0.37s0, the previously reported forward pair-tail theorem starting at A is such a state when s0 is sufficiently large that η(s0)=3/8. If wt(P−r)≤0.37s0, use instead the complementary ray starting at B+P≤B+2r=2A−B. These starts leave the required room.

Otherwise wt(P−r)=log₂(P/Q0)+1−w>0.37s0, so w<0.63s0+1. The short first tie proved in FIRST_TIE_SPAN.md supplies an actual C>A with d=C−A≤Q0·2^{w+1}≤B·2^{2−0.37s0}. Use a signed expansion d=sum U−sum V obtained by coding successive octal blocks with at most one positive and at most one negative digit per full block. For residues 0,1,2,3,4 select 0,1,2,4−1,4 with carry zero. For residues 5,6,7 select 1−4,−2,−1 with carry one. The carry is added to the quotient before the next block. Stop once the remaining quotient is <8 and write that top block in ordinary binary. There is no overlap between digit positions of adjacent blocks; all are distinct on each sign. If d has binary length m, processing ceil(m/3) blocks leaves quotient at most 1, so all used powers are at most 2^{m+2}≤8d. Therefore sum U and sum V are each <16d. For any nonempty subset of either sign with minimum Q', its size is ≤(log₂(B/Q'))/3+4 once 8d<B: each whole remaining octal block contributes at most one, the top contributes at most three, and rounding a partial first block costs at most one. The largest used power is ≤8d and hence s'=log₂(B/Q')≥0.37s0−5.

For all sufficiently large s0, all these powers are <B and C+sum V=A+sum U supplies distinct candidate multisets. At least one side fails; it must have a nonempty mask since its center alone is a coin. Delete least digits until the last failure (deleting its least digit succeeds) and apply RANK_STEP. The resulting actual grid ray has height h' bounded by s'/3+4, and s'≥0.37s0−5. For all sufficiently large s0, η(s')=3/8 and h'≤G(s'). Its start is ≤A+17d, hence ≤2A−B/4 for all sufficiently large s0. This is the forbidden state.

In conclusion the normalized spans of all first departures in any counterexample are bounded by a single unspecified absolute integer. This is weaker than the root statement. In particular finite exclusions through B=16384 do not cover the remaining ratios at arbitrarily large common powers of two. There is no practical bound or finite-case discharge in this argument.

## Relative separation on any fixed number of early intervals

The same counting argument gives an absolute D such that any two nonbinary centers in [A,A+B/4] are separated by at least B/D. Indeed their difference d<B/D has the octal signed encoding above with every bit ≤8d, so the entire last-failed suffix has height ≤s'/3+4 at normalized scale s'≥log₂(D/8); take D sufficiently large to ensure admissibility. Its start is at most A+B/4+16B/D<2A−B/4. This would be a forbidden state.

For every fixed nonnegative integer j, there is likewise an absolute bound K_j on the number of nonbinary centers in [A,A+jB/4]. Here the constants may depend on j. Induct on j. Suppose all nonbinary coins up to X=A+jB/4 number at most K_j. Work in [X,X+B/2]. A representation using a coin C>X has residual at most B/2, so this is its sole such coin, all residual coins are small binary powers and no nonbinary coin from before X can be present. A representation using only earlier coins can be counted after fixing the multiplicities of its nonbinary coins (at most K_j denominations each used at most 3+j times) and the number of copies of B (also at most 3+j). Along a Q-grid the low binary digits below Q are then fixed. Consequently there are at most const(j,K_j)V(s,h) old-only sites of rank at most h; all other sites admit the earlier fractional or aligned-center argument with C>X. The aligned centers live in an interval of length B/2, and their fake shell targets live in [X,X+3B/2], so the same O(2^s) target bound and O(2^{s/2}) Sidon bound hold. Raise S* as needed for the fixed old-only factor. The fractional and shell transfers start at or above X since they retain C, and consume less than B/8 in total physical advance. If two new centers lie in (X,X+B/4] with difference <B/D_j for a sufficiently large fixed D_j, the signed starter begins below X+B/4+16B/D_j and is admissible. By choosing D_j still larger the whole descent stays before X+B/2 and yields a contradiction. Thus at most 1+D_j/4 new centers occur, and induction follows.

This controls each fixed rescaled interval separately. It does not bound K_j uniformly in j, force all its centers onto one grid, or control an interval after an arbitrarily late denomination at constant absolute cost. No complete root implication follows.
