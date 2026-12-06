# Two remaining cardinality pairs at minimum exponent 16

For a finite set of positive exponents \(S\), let \(W_d(S)=\sum_{I\subseteq S} d^{\overline{|I|}}2^{\sum_{i\in I}i}\). Suppose \(c=|S|\) and \(n=|T|\) are odd, \(1\le c\le13{,}333{,}335\), \(3\le n\le13{,}333{,}333\), and \(\min T\ge16\). If \(W_1(S)=W_3(T)\), then \(\min S=\min T=16\) and
\[
(c,n)\in\{(13{,}260{,}659,\;305{,}781),\ (9{,}201{,}287,\;450{,}517)\}.
\]
The sets may have arbitrary gaps and unbounded maximum exponents. This implication leaves the original adjacent-support question open. The least catalog index corresponding to exponent 16 is 15.

The [minimum-17 theorem](https://github.com/tharunekam/math-work/blob/89efe730e2d07696103951f1e25013b3c2bf4a1e/research/math-fleet/workers/w403/adjacent-moments/leading-term/WeightedSeparation17.md) proves separation for every larger minimum. At exact minimum 16, equality of the valuations of the two moments minus one forces \(\min S=16\). The usual factorial comparison and canonical cardinality restrictions then apply. Comparing the directed normalized heads of all 6,666,667 odd factorials gives 4,238 smaller orders whose neighboring orders need inspection. The resulting 6,207 unordered pairs across the relevant exponents include 1,169 at exponent 16. Assigning the ordinary order \(c\) and exceptional order \(n+2\), and applying the cardinality restrictions, leaves 1,548 orientations.

For 1,546 of these, two independent factorial-head and reciprocal-precision runs produce empty frontiers. Each uses the [affine-window lemma](https://github.com/tharunekam/math-work/blob/9ce472310cab6bbfabc3c975812311eed0affe12/research/math-fleet/workers/w403/adjacent-moments/leading-term/WeightedSeparation21.md). The low modular equation retains every possible next bit, and disjoint normalized moment intervals or an impossible occupied-position count eliminate a branch. An empty frontier excludes every later maximum exponent. Both runs closed each orientation at the same last exponent.

| Verified group | Orientations | First replay (factorial bits / height budget) | Second replay (factorial bits / height budget) |
|---|---:|---:|---:|
| Closed through exponent 7,000 | 1,481 | 8,500 / 7,000 | 10,700 / 9,000 |
| Further closures through exponent 60,000 | 64 | 66,000 / 60,000 | 100,000 / 92,500 |
| \((3{,}682{,}643,\;49{,}153)\) | 1 | 88,000 / 82,000 | 134,000 / 125,000 |

For the 1,546 verified orientations the two replays tested 21,230,514 and 21,234,887 prefixes. Each reached a maximum width of 374 and a maximum exponent of 71,040, the latter at the singleton row of the table. The first replay used a window guard of 24 and 115 extra bits; the second used 37 and 161. The first pass originally evaluated all 67 longer cases together. Recomputing the 64-case group on its own preserved both outward-rounded anchor endpoints at 60,115 bits for each of its 112 distinct factorial orders.

The two residual orientations have nonempty finite frontiers. At exponent 60,000 the first retained 43 prefixes and had tested 17,222,303, with peak width 738. The second retained 261 and had tested 31,963,006, with peak width 1,600. Those two finite observations are diagnostics; the theorem above relies on exhaustion of the other 1,546 cases.

The verifier rebuilds the broad grid and both complete tables. The optional final flag also recomputes the two finite residual frontiers with their original factorial-head grouping.

~~~sh
node verify_weighted_16_residual.cjs --second-precision --open-frontiers
~~~

The JSON header specifies the column order for the compact row and stage arrays. It also lists the two residual pairs using cardinalities. The factorial-neighbor file and the optional diagnostic file use terminal orders wherever their fields say order. The catalog predecessor is credited to @kamijyojapan. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean)
