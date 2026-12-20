# Singleton first-wrap census through rank 37

**The one-black ring and the true singleton center agree only at circumference 8 among all positive circumferences through 61,287,170,055. Four distinct positive agreeing circumferences have diameter at least $2^{35}$. Every trillion consecutive positive circumferences contain at most 57 agreements** when using the nine later published odd records.

The two independent physical evolutions each completed $2^{37}=137,438,953,472$ ticks. The forward right-moving recurrence found its first differing site at index 86, a record value already printed in [Rowland, *Local Nested Structure in Rule 30*, p. 4](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf). The new agreement computation tested the 43 odd sites below that index for every possible lift of the earlier eleven half-size phases. The reverse two-track recurrence independently returned exactly the same fifteen half-size residues modulo $2^{37}$:

```
0 4 30643585028 32212254724 34359738368 51539607552 51539607556 65487765508 68719476736 68719476740 83751862276 100931731460 103079215108 120259084288 120259084292
```

The reverse representation stores pairs 0 through 43. Its final first-track bits are all zero. Its second track is the hexadecimal integer 0x80000000001, so its bit 43 is one. Consequently the two-track return-width test at bit 44 is true from its represented second-track input, regardless of the unrepresented first-track bit there. All 44 tested first-track positions for the phase-screen calculation itself are stored. The original reverse bound check stopped at a width equal to the number of stored pairs. Its corrected check uses this exact final second-track bit. The final segment resumed from the committed reverse state at 128,849,018,880 ticks. The transition table, recurrence and state representation were identical on both sides of that checkpoint.

The direct small-circumference comparison through 138, together with the next allowed positive half-size 30,643,585,028, proves the exclusion range. The next circumference 61,287,170,056 is a candidate for further tests. Rank 37 alone bounds upper density among all positive circumferences by $15/2^{38}$. Applying the nine later published odd record gates through rank 57 improves this to **$15/2^{47}$**. Both statements are unconditional on later uncomputed phases. Their inputs and the distinction between prior record values and the two new agreement computations are detailed in AGREEMENT-PROGRESSIONS.md.

## Uniform spacing and finite-window bounds

RANK-36.md proves the exact envelope given a necessary set of low phases and a set of forbidden two-adic pair-difference valuations. Here use $P=2^{37}$ and the fifteen displayed phases. For the nine higher gates the shifted mask is $\{2,3,5,9,12,16,18,19,20\}$. For every window of $L=qP+s$ consecutive positive half-sizes, the bound is
\[
15F(q)+M(s)\big(F(q+1)-F(q)\big).
\]
Here $F(N)$ counts integers in $[0,N)$ with all mask bits zero, and $M(s)$ is the largest number of the fifteen phases in a cyclic interval of $s$ positions. The bound is sharp among sets satisfying exactly these tests. The table for actual circumferences uses a half-size window of $\lceil H/2\rceil$.

| Consecutive positive circumferences $H$ | Maximum allowed number of agreements |
|---:|---:|
| $10^{12}$ | 57 |
| $2^{45}$ | 240 |
| $2^{58}$ | 61,440 |
| $2^{63}$ | 983,040 |
| $10^{21}$ | 106,598,400 |

For distinct genuine agreements the following are lower bounds on their diameter, measured in ordinary circumference units. To obtain them find the first $L$ with envelope at least $k$ and take $2(L-1)$. The first three rows below require only the finite rank-37 screen.

| Number $k$ of distinct agreeing circumferences | Minimum possible diameter under the tests |
|---:|---:|
| 3 | 6,463,422,464 |
| 4 | 34,359,738,368 |
| 5 | 34,359,738,376 |
| 10 | 137,438,953,480 |
| 100 | 5,085,241,278,472 |
| 1,000 | 282,162,171,478,024 |
| 1,000,000 | 9,232,749,359,211,216,904 |

The modular box recursion at precision 36 also proves that, in any $k$-dimensional integer box all of whose positive-circumference corners agree, at least $k-3$ side lengths are divisible by $2^{37}$. At precision 34 it gives the previous $k-1$ divisibilities by $2^{35}$. Its base step checks every nonzero modular direction and recurses on the intersection with the translate. The finite set contains 22 ordered cyclic nonconstant three-term progressions including repeats and 56 four-distinct-corner rectangle representations up to signs and side interchange. At full precision it contains antipodal pairs, which permit indefinite repetitions in the finite phase model.

## Reproduction and source binding

```sh
node rank37-scout.js 37 > actual-forward.json
node rank37-reverse-scout.js 37 > actual-reverse.json
node check-rank-extension.js actual-forward.json actual-reverse.json 37
node window-envelope.js
node window-envelope.js geometry-r37.json 500000000000
```

The full source-bound forward checkpoint is [eee4dd9f](https://github.com/tharunekam/math-work/commit/eee4dd9fa86c34111b12a2a9e125bddeff5c8af8), file blob `8f0a6970460af8011eca913f739eb971ab361319`. The reverse checkpoint is [8967bf3a](https://github.com/tharunekam/math-work/commit/8967bf3a4f8a41d581eadc301887bbe5e6cf0f3c), file blob `9ac06683ca6951795d3d34a4c83125a99eef3d66`. The corrected reverse source blob is `a8b58a4e33d042df9ff59eb76da9a805130e6ec8`. The archived earlier reverse checkpoints have the same transition implementation and original source blob `6eb168b3ad6c96544307d51b5e1823ed6be9ef01`. All table entries above were computed from the two equal phase lists using integer arithmetic. The separate pinned native jobs and the registered Rule 30 frequency statement have their own verification status.
