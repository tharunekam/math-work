# Sparse record masks in the Rule 30 return language

Let e_r be the first right-front site of the actual singleton Rule 30 orbit which changes between phases 0 and 2^r. Write J={e_r/2 : e_r is even}. If J contains intervals of arbitrarily large integer length, the set of positive circumferences for which the line and ring have equal first-wrap center bits has upper natural density zero. This criterion applies even when e_r/r has unbounded lower limit. It concerns the exceptional correction; the signed average on the ring diagonal remains unresolved.

## The input bits on record sites are independent

Use the sampled profile Φ(α)=(A,B) at dyadic phase α, with B_i(α) the bit at front coordinate 2i and time α+i. For e_r=2i, this bit is determined modulo 2^(r+1) and complements on adding 2^r. Thus it is a fair bit conditional on every choice of the lower r phase digits. Reading distinct even records in increasing r proves that all the corresponding B_i are jointly independent and fair under Haar measure. The same statement holds for odd records on A; infinitely many of those already imply that the all-white A event E has measure zero.

## An explicit forbidden word at every lag

Start the backward diagonal dynamics at an all-white A and any B. In west-to-east order its update at site j>0 is
`A'(j)=A(j) xor (A(j−1) or B(j−1))` and
`B'(j)=B(j) xor (A'(j) or B(j−1))`.
The anchored site 0 is constant. For d≥1, A at spatial site u+d after d ticks only needs the initial B bits at u,…,u+d−1. Indeed the propagation speed is one; the output A never needs the initial B at its own site, since its own earlier value only receives forcing from the west. With initial B=1,0,…,0 on that d-site interval, the output is black. To verify this, first extend those bits by white to the east and west. At k=1 the eastern tip A(u+1) is black and there are no black bits farther east. Inductively the next eastern site starts white, receives a black A or B from the previous tip and becomes black. West boundary conventions do not affect that tip computation, including when u=0.

Both assertions can equivalently be checked by comparing two initial rows: if their B bits agree on [u,u+d−1], induct on time through the backward cone, keeping both track values on [u+t,u+d−1] and only A at the last site u+d. In particular the word consisting of one black followed by d−1 whites cannot occur in any B whose initial blank section returns blank after d ticks.

## The quantitative and uniform consequences

Let E={α:A(α) is entirely white}. If α and α−d lie in E, the B row at α avoids the forbidden word just described. On q disjoint d-site intervals wholly contained in J, avoidance has probability (1−2^(−d))^q. Therefore
`μ(E ∩ (E+d)) ≤ (1−2^(−d))^q.`
There is no conditional independence assumption on E; the intersection is contained in this event on the unconditioned dyadic phase space.

If J has arbitrarily long intervals, q can be arbitrarily large at every fixed d; all the intersection measures vanish. Translation by 2^r converges to the identity in measure on the dyadic integers, by approximation by finite unions of residue classes. Consequently μ(E)=0. The previously established finite-prefix comparison then gives the stated zero upper density for the actual singleton correction set.

Conversely suppose that upper density is positive. Then μ(E)>0. There are finitely many odd records, and some fixed d=2^r≥2 has μ(E ∩ (E+d))>0. The quantitative bound permits only finitely many disjoint d-site intervals of even records, so sufficiently far to the east, no d consecutive sites are all in J. In the sorted list of even records every block of d−1 successive increments of e_r/2 then contains an increment at least two. Thus for all sufficiently large s and every m≥0,
`e_(s+m)−e_s ≥ 2m + 2 floor(m/(d−1)).`
This is a uniform statement over starting ranks. The earlier global criterion with liminf e_r/r≤2 follows. A long localized stretch of two-step growth still suffices if the initial or intervening jumps are very large.

## Sparse record masks and local density

There is a sharper condition that uses only the record positions tested by a returning language. Fix d and let X_d contain all two-sided B for which a blank first track is blank again at d, 2d and 3d. Let F_d be the corresponding fourfold intersection of E in the actual dyadic phase. An anchored B arising from F_d extends into X_d by filling both tracks with white west of the anchor. Site zero then keeps A_0 white and B_0 black at every tick.

For any finite subset I of J, let p_d(I) be the fraction of the 2^|I| bit assignments on I realized by the projection of X_d. For every family of pairwise disjoint finite masks I_1,…,I_m in J,
`μ(F_d) ≤ ∏ p_d(I_j).`
Each separate assignment event is measured against the unconditioned independent record bits. Compatibility of their joint extensions can only reduce the left side. In particular, if F_d has positive measure then for each fixed q there is a spatial threshold beyond which **every choice of q even-record sites realizes every q-bit assignment** in X_d. Otherwise greedily select infinitely many disjoint bad q-site masks; each costs a factor at most 1−2^(−q). This rule permits arbitrarily large gaps within every mask.

Let P_d(L) count length-L blocks occurring anywhere in X_d, and let U(L) be the maximum number of record sites from J in any length-L interval. The projection bound on a maximizing interval gives `P_d(L) ≥ μ(F_d) 2^U(L)`. The block count is submultiplicative, and U is subadditive, so if F_d has positive measure the spatial entropy of X_d is at least the **upper Banach density** of J, namely lim U(L)/L. Consequently positive upper density of actual first-wrap agreements forces this bound at every sufficiently two-divisible d. This compares the full bulk language with the densest windows in the actual record set, allowing those windows to begin arbitrarily far to the east. Earlier prefix-entropy bounds used a window beginning at the fixed origin and an anchored language. Bulk and anchored entropies need not coincide.

The mask test can be used directly without an entropy estimate. For each of a sequence of increasingly two-divisible d, it suffices to find disjoint record masks with divergent sum of the missing fractions 1−p_d(I_j). The product bound then makes μ(F_d)=0. As an illustration of the distinction in hypotheses, long bursts of a repeated 110 record-occupancy pattern interspersed with long deserts have upper Banach density 2/3, can have zero density along origin-based prefixes, and need never contain three consecutive record sites. This illustrates the criterion's form; it is not a description of the observed Rule 30 records.

## A periodic ring can realize every distant fixed-size mask

Suppose μ(F_d)>0. Build the finite overlap graph of the four blank-section constraints as in PERIODIC-RETURN-TEST.md, with at most M=2^(3d) vertices. Every one-sided path eventually stays in one strongly connected component because its component index can change only finitely many times. By partitioning the positive-measure event into countably many choices of component C and starting position T, one fixed C,T carries positive phase mass. Take C to be cyclic, as a finite component supporting an infinite internal path must be.

Apply the disjoint-mask argument to that positive portion. For every fixed q there is a threshold T_q≥T such that at any q record sites n_1<…<n_q beyond T_q, all q-bit patterns occur on paths lying in this **same component C** on the observation interval. Between the vertices at n_1 and n_q there are n_q−n_1 edges. From the ending vertex return to the starting vertex within at most M more edges. When the observation interval has length zero use a positive return loop; if the endpoints already agree on a nonempty path the added length can be zero. The resulting closed walk represents a periodic B row on a ring, with the vertex at n_1 aligned at its original phase. Its period is at most n_q−n_1+M and its four first-track observations are all blank.

Thus positive correction upper density forces, for each sufficiently two-divisible d, all patterns on every sufficiently distant fixed-size even-record mask to occur on spatial rings whose circumferences have this explicit linear bound in the mask span. The period and the ring input can depend on the assignment. This test can use highly nonconsecutive record sites and can reject a lag even when unrelated parts of the bulk graph have branching.

## Relation to the verified sources

`PulseCensus.bound` and `Rule30RecordThickness.corrections_sparse` in the existing #480 package already prove the single forbidden pulse counting argument and the thick consecutive-record criterion. `RecordSpeed.runs_of_slow` supplies the global-speed corollary. The first three sections give a Haar-space proof and an explicit uniform inequality over starting ranks. The disjoint sparse-mask projection bound, eventual shattering of every fixed-size tail mask, and upper-Banach-density entropy criterion are subsequent mathematical deductions. Their all-scale hypotheses for the singleton remain open.
