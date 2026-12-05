# Complete census through input index 150,000,000,000

Let T(n)=n(n+1)/2 and D be the adjacent-decimal-difference transform. All five independent comparison jobs succeeded in [run 47499889371](https://github.com/tharunekam/math-work/actions/runs/47499889371) at source commit 60d49723d383610a2ba11c6f4716f5cf0f8b6b3a. These intervals partition (44,000,000,000,150,000,000,000] and contain exactly 106,000,000,000 integer indices. Both pinned C++ implementations agreed on every reported pair. The driver also confirmed each witness with an independent arbitrary-precision decimal transform and verified that both implementations reproduced the 14-member short control.

| Inclusive range | Tested | Hits | Hosted job |
|---|---:|---:|---|
| 44,000,000,001–50,000,000,000 | 6,000,000,000 | 0 | [145611286530](https://github.com/tharunekam/math-work/actions/runs/47499889371/job/145611286530) |
| 50,000,000,001–75,000,000,000 | 25,000,000,000 | 1 | [145611286832](https://github.com/tharunekam/math-work/actions/runs/47499889371/job/145611286832) |
| 75,000,000,001–100,000,000,000 | 25,000,000,000 | 0 | [145611286830](https://github.com/tharunekam/math-work/actions/runs/47499889371/job/145611286830) |
| 100,000,000,001–125,000,000,000 | 25,000,000,000 | 0 | [145611286736](https://github.com/tharunekam/math-work/actions/runs/47499889371/job/145611286736) |
| 125,000,000,001–150,000,000,000 | 25,000,000,000 | 0 | [145611286751](https://github.com/tharunekam/math-work/actions/runs/47499889371/job/145611286751) |

The sole witness in this extension has n=66,935,936,095, T(n)=2,240,209,770,490,429,892,560 and D(T(n))=24,229,207,459,427,117,316=T(6,961,207,863). W109's earlier complete census through 44 billion had 137 indices including zero, giving 138 terms through the new endpoint. The previously documented OEIS minimum at 22 digits is credited to Sean A. Irvine. The present independent census establishes the count and maximum at this length as well.

## A complete decimal length

A triangle has exactly 22 decimal digits if and only if

    44,721,359,550 ≤ n ≤ 141,421,356,236.

For the lower cutoff, its preceding triangle is 999,999,999,977,827,421,475 and the next is 1,000,000,000,022,548,781,025. At the upper cutoff the triangle is 9,999,999,999,885,518,721,966 and the next is 10,000,000,000,026,940,078,203. Monotonicity of T and complete coverage prove there is **exactly one** 22-digit member of A087597. In the OEIS sequences of digit-length minima and maxima this supplies the exact equality

    A087599(22) = A087600(22) = 2240209770490429892560.

A087599 recorded a table through 23 digits. The public A087600 entry described a table through 21 digits when checked on December 5, 2026, crediting Sean A. Irvine for terms 20 and 21. This packet gives an extension of that displayed A087600 table. Sources: [A087599](https://oeis.org/A087599) and [A087600](https://oeis.org/A087600).

## Two more confirmed members beyond the complete prefix

Two [23-digit triangles](../growth/repdigit-neighborhoods/README.md) bring the finite lower bound to at least 140 distinct members. Their input indices are 333,098,297,181 and 333,395,920,254. Their order in the full sequence has not been determined by this sweep. The [complete canonical membership source](Census150.lean) makes only finite membership and distinctness claims. Exhaustiveness and ordinal 138 follow from the coverage receipts.
