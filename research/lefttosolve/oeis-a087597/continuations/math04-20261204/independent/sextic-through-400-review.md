# Signed sextic receipt coverage through leading value 400

I checked the completed result records for every leading output coefficient from 101 through 400. The four baseline intervals contain 100 integer-indexed rows. The nine accelerated intervals contain the next 200, including a separate row for 400. Every row has an empty hit list. Earlier records cover 1–100. The complete degree-four output-index branch of the specified denominator-three plateau therefore has no solution for leading coefficients 1–400. The original A087597 infinitude question remains open.

## Receipt coverage

For each file I parsed its JSON, checked the inclusive scope against the exact ordered list of leading coefficients, and verified the unrestricted-other-coefficients flag. I checked the reported counters were nonnegative integers and every hit list was empty. Sorted together, the recorded intervals cover 101–400 exactly once. I recalculated the totals and maxima below from the individual rows. A missing terminal-root counter is zero in the program’s counter representation.

| Inclusive leading range and receipt | Nonnegative cases | Positive odd terminal-root occurrences | Largest candidate terminal index | SHA-256 |
|---|---:|---:|---:|---|
| [101–125](../pell/sextic-signed-101-125.json) | 132,172 | 3,584 | 618,099 | d32bd8934c41cc4924fdfaf3ad89e5dda0e26b6764af9cf9c736c2678495aee8 |
| [126–150](../pell/sextic-signed-126-150.json) | 651,978 | 57,921 | 4,495,562 | 3dc2e147e9640f58d9dcec33c3c97dbe3f1ca171c6ce0e22cc9a20a299679294 |
| [151–175](../pell/sextic-signed-151-175.json) | 1,557,802 | 24,570 | 4,333,434 | c86d4a146de0ab81199aa22095d91e608fd26fb42a8d1307d293015631f7c16e |
| [176–200](../pell/sextic-signed-176-200.json) | 466,708 | 27,309 | 3,495,322 | 1365b053839d0dcc7ddf30daaad7f8798a7a8483db4fc96829751f08ac209d82 |
| [201–225](../pell/sextic-accelerated-201-225.json) | 1,719,274 | 65,493 | 3,088,264 | 250608fbc815e991ed1a76fdcd718daa69e7597441baff6c433c1a37d303536c |
| [226–250](../pell/sextic-accelerated-226-250.json) | 1,292,400 | 123,854 | 25,897,734 | 1a58781697bdfc6df997fcb64e4a01e6b72ca71525e452d4933416a77f2dddf8 |
| [251–275](../pell/sextic-accelerated-251-275.json) | 392,742 | 12,742 | 25,264,092 | d655c3dea179fcf3651757327ce0a09518df639a7ce4570eb7aacff5b39cd6a9 |
| [276–300](../pell/sextic-accelerated-276-300.json) | 1,793,194 | 58,764 | 23,055,697 | d55f4042d00be473279cbdbd465c5541311ff7a8909947eca04cc588c660e9ca |
| [301–325](../pell/sextic-accelerated-301-325.json) | 2,444,412 | 18,902 | 21,658,492 | abe93f1c6bf6abc2fec5e4f18ebe1caa19342b4ddb4531537b3f704ac288bb79 |
| [326–350](../pell/sextic-accelerated-326-350.json) | 3,053,478 | 130,605 | 19,268,867 | 6aeb187f8e0a4b6e339281c388087c22fe8c101f1795514bfd8efd97f9b7f46f |
| [351–375](../pell/sextic-accelerated-351-375.json) | 1,758,092 | 17,768 | 17,802,367 | 6b75d65db166a198b7e61fa8054b0df6c82812f6c3c85fe894bd7d3c7bcdf5e3 |
| [376–399](../pell/sextic-accelerated-376-399.json) | 1,357,860 | 45,927 | 17,146,787 | c4ef5830073fd933c56fc452450d9b328f21dd321194e5f85288fabecc6bf9f4 |
| [400](../pell/sextic-accelerated-400-400.json) | 685,288 | 219 | 14,998,204 | 2c21680a092ef65e7651f6fa26a7b03a6d02cc21a479d536069f40dc68761e86 |

The baseline 101–200 subtotal is 2,808,660 nonnegative cases and 113,384 positive odd terminal-root occurrences. The accelerated 201–399 subtotal is 13,811,452 and 474,055. Including the separate run at 400 gives 14,496,740 and 474,274 for 201–400. Combining both groups with the previously reviewed 1–100 receipts gives **17,832,254 nonnegative cases, 603,261 positive odd terminal-root occurrences, maximum terminal index 25,897,734, and zero hits** over 1–400. The counters measure intermediate occurrences in the signed sextic search. [Earlier receipt review](sextic-and-degree-partition-review.md)

## Mathematical scope

The sextic branch with a nonzero linear coefficient uses the baseline signed construction for 1–200 and its mathematically equivalent acceleration for 201–400. At degree six, an absent linear term reduces to a cubic in the squared variable, already covered through 600. At degree five, the top filters exclude 1–399 and separate valuation contradictions exclude 400. Degree seven violates the two-exponent reduction, and degree eight violates the exact support relation. The conclusion for all input degrees at each leading value uses that intersection of results. The numerical sweep of the quintic interior covered a partial range. Closure at 400 follows algebraically. [Degree partition](sextic-and-degree-partition-review.md) · [Quintic closure review](quintic-leading-review.md) · [Acceleration review](sextic-acceleration-review.md)

I independently reviewed the two exact programs and tested the accelerated generator against its baseline as described in the linked reports. I checked these thirteen additional receipts without rerunning their leading intervals or independently observing their process exits. Earlier baseline attempts on 201–399 contribute no rows to these totals. This is ordinary mathematical and computational evidence. No Lean or official checker ran.
