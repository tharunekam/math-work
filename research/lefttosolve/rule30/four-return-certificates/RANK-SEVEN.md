# The exact three-return width at valuation seven

For **every odd integer** $u$, an anchored two-track Rule 30 trajectory cannot have its first 35 first-track sites all white at each of $t,t+128u,t+256u$. Width 34 is possible. The initial word $B=\mathtt{0x352c6096f}$, with its first track white, works at $u=134281$. Direct evolution checked both later observations at ticks 17,187,968 and 34,375,936.

Width counts the fixed anchor $A_0=0,B_0=1$. At every other site $i$, one tick gives $A'_i=A_i\mathbin{\mathrm{xor}}(A_{i-1}\lor B_{i-1})$ and $B'_i=B_i\mathbin{\mathrm{xor}}(A'_i\lor B_{i-1})$. A white observation means $A_i=0$ at all sites under consideration.

This extends the three-observation bounds for valuations 0, 1, 3, 4, 5 and 6. The valuation-two four-step exception and its full finite classification are proved separately. These are statements about the anchored tracks in the singleton first-wrap reduction. The signed mean of the original Rule 30 center remains open. [Four-step exception](EXCEPTIONAL-RAY.md)

## First 32 sites

We tested both extensions of every word whose first track can return white at $d$ and $2d$ for a common $d=128u$. One implementation followed each finite physical orbit from its specified all-white initial first track. It reconstructed the exact union of odd classes at every width. At width 32 it had taken **4,560,100,605** ticks in all. An independent program integrated a single temporal column from its western neighbor, processing 32 consecutive time bits per machine word. It recovered the same word counts, all the same classes and the same four terminal words.

The only possible classes at width 32 are $u\equiv\pm134281 \pmod{1048576}$. For the positive class, the only initial second tracks are $\mathtt{0x52c6096f}$ and $\mathtt{0xd2c6096f}$. Each has exact period $P=134217728$. The two words for the negative class are their physical images at $2d$ for $d=17187968$. In each of these two complete cycles all 32 first-track sites are white at just eight phases. The full list of words, residues and phases is in the accompanying data.

## Every higher lift on the last three sites

Write $\delta=17187968$. Every spacing from the positive class is $d=\delta+nP$. The western 32-site state recurs after $P$ ticks. On the three additional sites, let $f$ be the permutation over one full western period and let $g,h$ be the permutations over the first $\delta,2\delta$ ticks. They are permutations because the finite update is triangular in the individual track bits when the western input is fixed. For a starting three-site pair $s$, its two observations are
\[
g(f^n(s)),\qquad h(f^{2n}(s)).
\]
Each of the eight starts with a white first track lies on a finite $f$-cycle. Traversing that cycle therefore checks every integer $n$, including negative lifts.

The replay constructs the six permutations for the two allowed western words in two independent ways. The first composes the transformations associated with eight-symbol western blocks. The second evolves every one of the 64 starting states directly in disjoint bit lanes, one western tick at a time. All six complete maps agree entry by entry. In their cycle enumeration there is no lift for which the first track remains white on all three further sites at both times. The explicit witness reaches two further sites. Reversing the time order of a triple sends its nonzero spacing to its negative and preserves the three white observations. The exclusion therefore includes the negative class as well. Combined with the lower-valuation theorems, a 35-site triple can occur only when the spacing is a multiple of 256 or belongs to one of the two classes $\pm4\pmod{2^{23}}$ at valuation two.

Run `node verify-rank-seven-prefix.js` for both full computations up to width 32. Run `node verify-rank-seven-cycles.js` to replay every white phase of the two western cycles. Run `node verify-rank-seven-suffix.js` for the two complete permutation calculations, all their cycles and the direct 34-site witness. The two base words and eight white three-site starts give 112 cyclic lift cases in total. Of these, 56 fail on the first extra site, 40 on the second and 16 on the third.
