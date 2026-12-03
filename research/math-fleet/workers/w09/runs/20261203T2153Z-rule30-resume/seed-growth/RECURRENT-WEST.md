# Recurrent western windows of the actual Rule 30 seed

Research checkpoint, 2026-12-03. Exact target `Rule30.centerColumn_not_eventually_periodic` remains open. The claims below are ordinary mathematics. No Lean verification or prize submission was performed.

Let x(t,j) be Rule 30 from the one black cell at 0, with local update l XOR (c OR r). Intervals contain both endpoints. For a finite interval I let r(I) be the number of different spatial words x(t,I) seen at infinitely many ages. Thus for each fixed I all sufficiently late ages have a recurrent I-word. The cutoff can depend on I. Let W_m(t) consist of x(t,0),x(t,-1),...,x(t,-m), in that order. Its length is m+1, and reversing the order used to read an interval preserves the count.

## 1. Unconditional quantitative consequence of Jen and Kopra

For every interval J=[a,b] with b-a+1 at least 2,

    r([a-1,b+1]) >= r(J)+1.

Indeed every recurrent J-word admits a recurrent extension to the larger interval, by infinite pigeonhole. If the counts were equal each J-word would have exactly one recurrent extension. On a time tail all larger-interval words are recurrent. On this tail the current J-word would determine this extension, which the radius-one update maps to the next J-word. This gives a deterministic map on a finite set, so the J-trace would be eventually periodic. Its projection onto any adjacent pair would then be eventually periodic, contradicting Jen's width-two theorem. Every interval of length at least two has at least two recurrent words, by the same theorem. Trimming [-m,0] from both ends until two or three sites remain proves for every integer m>=1 that

    r([-m,0]) >= 2 + floor((m-1)/2).

This count holds at arbitrarily late times. By itself, the observation that the times 0,...,m have m+1 distinct W_m only gives a lower bound for the all-age vocabulary: the moving left edge is visible in that early sample. No disjointness between the two sets of words is asserted.

The strict-extension argument specializes the argument in the proof of J. Kopra, *Rapid left expansivity, a commonality between Wolfram's Rule 30 and powers of p/q*, Theoretical Computer Science 946 (2023), 113668, Theorem 4.7. The same paper's Corollary 3.7, attributed to E. Jen [7], Proposition 3, gives exactly the needed statement for every spatial pair and every seed with a leftmost nonzero cell, provided the ECA is left permutive and left spreading. Rule 30 is permutive in l and its single black left edge advances left one cell each tick because f(0,0,1)=1 and f(0,0,0)=0. Thus this lower bound is a quantitative corollary of prior work, not a new solution or a priority claim. Source: https://doi.org/10.1016/j.tcs.2022.12.018

## 2. Conditional one-sided growth and a per-phase bound

Assume just for this section that the center c(t)=x(t,0) is P-periodic from T on, with P>=1. For 0<=phi<P, r_m(phi) counts W_m occurring infinitely often at times T+phi+nP (n>=0), and S_m is the sum of these P counts. Words belonging to different phases are counted separately in S_m. For every m>=1,

    S_(m+1) >= S_m+1,    S_m >= P+m.

For each phase restriction deletes the leftmost spatial site and surjects from recurrent (m+1)-radius words to recurrent m-radius words. Equality of total counts would give unique extension at every phase. Beyond the finitely many last occurrences of transient larger words, the current phase and W_m would then determine W_(m+1). These data determine W_m at the next time: the periodic driver gives the next center, and the update at every negative position in [-m,-1] uses only the available window [-m-1,0]. The next phase is also known. Thus the finite set of phase-tagged W_m would evolve deterministically, making the pair at -1,0 eventually periodic, in contradiction with Jen. At m=1 each phase has at least one recurring word, and equality S_1=P would already make that pair P-periodic on a time tail. Hence S_1>=P+1, proving the displayed lower bound by iteration.

Separately, for every phase and m>=1,

    r_m(phi) >= floor(m/P)+1.

Write a(t)=x(t,-1). It is not eventually periodic under the assumed periodicity of c, since a common multiple of periods would make their pair eventually periodic. At phase phi, W_m is in bijection on the actual observed words with the length-m temporal a-block starting at that time. Indeed the fixed center driver updates the western half. At time h the bit at -1 has the form x(t,-1-h) XOR a function of the h inner initial bits and the boundary driver. The coefficient one comes along the unique fastest path made of left inputs. For h=0,...,m-1 this gives an invertible triangular transformation between m western bits and m successive a bits; the initial center is fixed in the phase. It preserves repeated occurrences in both directions.

Starting at T+phi, group the a trace into consecutive nonoverlapping P-letter blocks, regarded as letters. The resulting sequence is not eventually periodic, since a periodic block sequence would imply an eventually periodic a trace. For k>=1 the resulting sequence has at least k+1 recurrent length-k factors. Otherwise one passes to a tail after all last occurrences of transient length-k words and applies the one-sided Morse-Hedlund theorem (Kopra, Theorem 4.1). These factors are distinct a-words of length kP starting in the specified phase. Every such recurring word has a recurrent extension to length m>=kP in the same phase by finite pigeonhole. Taking k=floor(m/P) gives the bound, with k=0 handled by the existence of at least one recurrent word.

## 3. Remaining obstruction

These are linear lower bounds. They do not establish unbounded D(m)/(13/11)^m for the actual seed, where D(m) counts all W_m. Sponsor PR 533 already states the stronger seven-cell upper cap at this base under eventual periodicity. A new actual-orbit argument would need sustained branching, for instance a super-(13/11)^m subsequence of attainable windows, or a contradiction using another feature of the seed. The finite-state contradiction above guarantees at least one branching recurrent word somewhere at the next width. It yields no fixed positive density of branching words. Source: https://github.com/WolframInstitute/Rule30PrizeKit/pull/533
