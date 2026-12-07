# Exactly which cyclic orders work at the sharp integer scale

Choose, for each prime \(p\le59\), an arbitrary translate of the first \(\lfloor111/p\rfloor\) multiples of \(p\) in a cyclic group of order \(m\). The 17 rows admit distinct representatives for every choice of translates at **every order \(m\ge185\)**. This is sharp as an eventual threshold. The **least individual passing order is 75**. Between these two values the result depends on \(m\).

At order 184 the positions \(\{0,41,88,141\}\) contain these five complete rows. All coordinates in the table are taken modulo 184.

| Prime | Row |
|---:|---|
| 41 | 0, 41 |
| 43 | 141, 0 |
| 47 | 41, 88 |
| 53 | 88, 141 |
| 59 | 88 |

At every order from 1 through 74 a deficient family also exists. The complete list of other failing orders is

    76, 78, 79, 80, 81, 84, 86, 87, 88, 90, 91, 92,
    94, 95, 96, 98, 99, 100, 101, 102, 103, 105, 107,
    109, 113, 115, 117, 119, 121, 125, 127, 131, 132,
    133, 137, 141, 143, 146, 148, 152, 156, 158, 162,
    168, 174, 184.

The [exhaustive cyclic search](LeastCyclicModulus.md) checks all orders from 1 through 297 and records 120 failing and 177 passing orders. Every failure records the actual start of each row and a deficient occupied set. Each positive case covers every cardinality. The range contains 11,177,056 visited search states. The [gap and packing argument](../unrestricted/CyclicProgressions.md) establishes every remaining order from 298 onwards by lifting a potential obstruction to an integer obstruction. The unrestricted integer computation is separate from the cyclic search.

Run `node cyclic_hall.js 1 297` and compare its output byte for byte with `moduli-1-297.json`. The second verifier `node independent75.js least-modulus.json` checks all 74 smaller counterexamples and independently tests order 75 by completing a single row to a potential deficient set. At most four sites are missing from the initial row in this calculation. It tests 4,135,843 candidate completions without assuming the candidate's points are connected.

This classification is an exhaustive finite computation together with a mathematical large-order bound. It supplies an independent way to check the unrestricted integer result at scale 111 and to specialize it to actual translates of 111-slot intervals.

The [independent row-by-row verifier](RowCover.md) reproduced every classification through order 297 and confirmed each of orders 298 through 424. Together with the elementary 424 step-length bound, it yields a second proof of the entire classification. Pinned Lean separately checked the general theorem lifting a matching of residues to a matching of original points.
