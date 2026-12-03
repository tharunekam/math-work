# Exact dyadic quantization at every fixed relative horizon

Candidate paper theorem for independent review, 3 December 2026. Dependencies are the paper results in LARGE_NORMALIZED_SPAN.md, FIRST_MICROPHASE.md, RANK_STEP.md and LOCAL_DESCENT.md. No formal verification of this argument is claimed.

**Theorem.** For each fixed real L≥2 there is an integer T_L such that for any actual system satisfying the root assumptions with first departure A=B+r after B=2^k, every nonbinary coin C≤LB is an integer multiple of B/2^{min(k,T_L)}.

This is exact divisibility, rather than closeness to the lattice. T_L is not explicitly bounded here in practicable terms. It can depend on L.

We prove the theorem by contradiction along a sequence of such systems. Normalized magnitude means an integer divided by its system's B. A macroscopic entry in a sequence means one whose normalized magnitude stays bounded away from zero; a microscopic one has normalized magnitude tending to zero. All subsequences below are ordinary subsequences of a sequence of actual natural-number systems.

## Counting at a bounded physical horizon

The fixed-horizon corollary of LARGE_NORMALIZED_SPAN.md supplies a uniform finite bound on the number of nonbinary denominations ≤L'B for each fixed L'. In any representation of a total ≤L'B each such denomination and B itself occur with multiplicity at most floor(L'), so there are O_{L'}(1) possibilities for the entire multiset of denominations ≥B (the constant does not depend on k). Remaining denominations in an optimum are different powers <B. For a Q-grid of fixed phase, Q=B/2^s, each particular ≥B multiset fixes all residual bits <Q. Thus it can help cover at most V(s,h) sites of rank ≤h in the whole test interval, regardless of its own cardinality.

It follows that there cannot be whole ray bounds f(N+tQ)≤h on a sequence with N/B bounded, s→∞, and h≤0.4s eventually. In each system inspect 2^s sites: their physical width is less than B. The O(1)V(s,h) coverage bound contradicts 2^s because H(0.4)<log2. This applies in particular to bounded h. No location of N relative to 2A is required here.

A second consequence is separation of different bounded optimal macroscopic tuple sums. Suppose U,V are two (possibly nonsingleton) optimal multisets of uniformly bounded cardinality, all entries ≥eB for some fixed e>0, their sums are at least B/2 and at most L'B, and their sums differ by 0<d=o(B). Write d=sum P−sum M using the signed octal coding. All these digits are ≤8d<eB, so augmenting the corresponding distinct bases U,V by P,M gives two different representations of the same total. On a failed side, delete smallest mask digits until the last failure; its base is optimal so the procedure stops. The general RANK_STEP gives a ray with step Q' the smallest remaining digit and height h'≤max(|U|,|V|)+s'/3+4, where s'=log₂(B/Q')≥log₂(B/(8d))→∞. The predecessor excludes Q' because all its base entries are ≥eB. The chain through 2^{h'}Q' exists and the predecessor has enough positive mass, since 2^{h'}Q'/B→0 and its base sum is at least B/2. The new start divided by B stays bounded as the masks sum to <16d on either sign. This contradicts the preceding coverage bound.

In particular, suppose y/B stays within a bounded interval above 2, 0<d=o(B), and both f(y),f(y−d) stay bounded. Then along any subsequence the least entry of R(y) divided by B must tend to zero. Otherwise pass to a subsequence on which all R(y) entries are macroscopic. Order the boundedly many entries of R(y−d) and thin so each is macroscopic or microscopic (bounded real sequences, a positive limit or zero; also fix the cardinality). Retain only its macroscopic submultiset V, still an optimum. Its omitted total is o(B). Thus sums of R(y) and V differ by the strictly positive d+o(B), their entries are macroscopic and bounded in number, and their sums are ≥B/2 eventually. This contradicts separation. A microscopic denomination in these systems is necessarily a binary power <B.

## General fractional transfer at a bounded horizon

Let an actual whole ray have height m, dyadic step D with 2^mD≤B, and start N. For a ray site y≥B suppose R(y) contains a fractional bit <D. In LOCAL_DESCENT use as U all entries of R(y) that are ≥B, counted with multiplicity, and as E its distinct remaining binary powers. U is nonempty because those smaller powers sum at most B−1; it is an optimal submultiset. The proof there uses only that U is optimal, |U|≥1, no grid powers involved in the masks are in U, and its sum is at least B. It therefore gives a ray of height m'≤m starting at N'≤y+(2^m−1)D, with 2^{m'}D'≤2^{m−1}D. If m'=m, no digits were removed before the last failure, so D'=min(E) is the least small digit of R(y) (the adjoined digits are all ≥D). This general statement does not require y<2A or just one high coin.

## Excluding a first microscopic phase at bounded location

Suppose along a sequence there is a nonbinary coin O with O/B bounded, all previous high coins on a fixed normalized grid Q₁/B=2^{-s₁} (s₁ fixed), and lowbit(O)/B→0. We assume Q₁ divides Q₀=lowbit(r) and Q₀/B is fixed along this subsequence. At every Q₁-multiple n≥A, the original forward ray through A at step Q₀ supplies f(n)≤H₁=wt(r)+log₂(Q₀/Q₁), by adding the binary digits of n mod Q₀. Here A is a multiple of Q₀. After thinning wt(r) is fixed, and H₁≤s₁. O is the first high coin outside Q₁ because all previous high coins lie on it and O does not, eventually.

The proof of FIRST_MICROPHASE.md applies to this older grid Q₁ and bound H₁ in place of Q₀,h: its only use of the original forward ray was to bound old rank at floor(O/Q₁)Q₁≥A, and its old-only counting only uses divisibility of previous nonbinary coins. Thus c=Q₁−(O mod Q₁) has uniformly bounded binary weight. Thin once more so each of its finitely many bit positions, measured by log₂(B/bit), is constant or tends to infinity. At least the lowest bit is microscopic, since lowbit(c)=lowbit(O) eventually. Write c=c_big+d where c_big consists of the fixed normalized positions. Then d>0 is microscopic and

    O=x−d,   x=ceil(O/Q₁)Q₁−c_big.

There is a dyadic q with q/B fixed, dividing both Q₁ and x. In particular x/B is bounded. All multiples n≥A of q have f(n)≤H=wt(r)+log₂(Q₀/q), a fixed integer after thinning, and q2^H≤B. This uniform coarse ray is our initial state (start A, step q).

Consider at any stage a sequence of actual rays f(N+tD)≤m, 2^mD≤B, with m fixed, 1≤m≤H, N/B bounded, and D/B bounded away from zero. If raw steps have a subsequence D/B→0 then the bounded-horizon counting contradiction already applies. Otherwise we may thin to a fixed dyadic ratio D/B. Select a multiple tD of q such that

    tD ≥ x+A+3B,     tD < x+A+4B.

Such a choice exists because the common period lcm(D,q)=max(D,q)≤B (or use a weak upper inequality when endpoints coincide). Put y=N+tD. Its normalized magnitude is bounded above and >2, and its rank is at most m. Crucially

    y−d = N + O + (tD−x)

has rank at most m+1+H since tD−x≥A is a q-multiple. This is valid whatever phase N−A has acquired in earlier transfers. The fixed-horizon tuple separation conclusion now forces the least entry of R(y) to be microscopic. It is <D, so use the general fractional transfer. Its new start N'/B stays bounded. If m'=m along an infinite subsequence, D' is that microscopic least entry, and bounded-horizon counting contradicts the resulting bounded-height ray. More generally any subsequence with D'/B→0 gives that same immediate contradiction. On a remaining infinite subsequence we must have m'<m and D'/B bounded away from zero. Thin to fixed m',D'/B and repeat. The number of strict height drops is less than H. This contradiction excludes the assumed first microscopic leak.

Physical locations may move by several O(B) blocks per stage in this argument; only a finite number of stages is needed because an unchanged height would give an immediately contradictory microscopic grid. The earlier fixed-horizon K_j result is exactly what permits this movement. If O/B is unbounded these counting arguments cannot be used without additional input.

## Passing from sequences to exact divisibility

If the theorem failed at a fixed L, choose actual systems with a high C≤LB and log₂(B/lowbit(C))→∞. The large-normalized-span theorem bounds s₀=log₂(B/Q₀), so thin to a fixed s₀ and a fixed normalized first offset r/Q₀. The fixed bound K_j supplies uniformly finitely many nonbinary coins through LB; pass to fixed count and order them. For each of these finitely many coordinates, thin so log₂(B/lowbit(C)) is constant or tends to infinity. There must be a first diverging coordinate O. All previous high coins (including A, whose low bit equals Q₀) are exactly on a common grid Q₁/B=2^{-s₁} with fixed s₁≥s₀. O/B is bounded by L. This is the excluded first microscopic leak, proving the asserted universal T_L.

Consequently dividing the portion through LB by this quantum gives an actual finite normalized model for all totals divisible by it. An optimum at such a total cannot use any smaller binary powers: they are distinct, have sum below the quantum, and all other available coins are divisible by it. Thus uniqueness and binary growth transfer at the aligned totals with room in the horizon. This finiteness does not provide a proof of impossibility for those finite models, a practical value of T_L, or a universal horizon at which all model extensions terminate.
