# First-departure exclusions through normalized span fourteen

Suppose A=B+Qu is the first nonbinary coin after B=2^k, where Q is the largest power of two dividing A−B, u is odd, and B/Q=2^s. The rank-step, order-two, and rank-three and rank-four corridor arguments give two finite conclusions under the root assumptions.

* Every s≤14 is excluded, uniformly in Q.
* At every ambient scale, the normalized odd part u must be at least 19093. This lower bound is necessary and does not establish that 19093 can occur.

These statements use executable integer checks and the cited paper results. They are not Lean theorems or a solution of the registered MO problem.

## Charging the physical margin locally

The rank-four companion verifier checks impossible covering widths W at dimensions j=7 through 19 by exhaustive search, and at dimensions 20 through 27 by integer-dual gates. HEIGHT_FOUR_BULK.md checks the remaining gates through 35 and a fixed-shift tail. Each step costs c_j=(W+6)2^(−j) in units of B. A drop to rank three has a dyadic step no larger than the rank-four step, so the rank-three budget g₃(j) is sufficient at that terminal transfer.

At steps 7 through 19, the published search can use prohibited mask differences whose validity requires 0.7B additional room below 2A. Charge that margin at the stage where it is used. The next eight integer-dual gates inspect only positive normalized center differences δ<d, for block width d=2048, 4096 or 8192. A prohibited difference is the difference of ordinary binary masks of weight at most three after carrying any repetitions. Cancel their shared bits. If δ>0 and P is the largest remaining bit, it lies on the positive side. The other side has sum at most 7P/8. Thus P≤8δ, both sums are at most 7P/4≤14δ, and any side with three remaining bits has minimum at most P/4≤2δ. In particular for these gates the unmatched bits all lie strictly below B in physical units. The two surviving masks give the same total when added to the corresponding actual centers. A failed triple is excluded with normalized room

    14d/2^j + g₃(j−log₂(2d)),

and shorter masks are globally protected. Both resulting representations are distinct, since the larger of the actual centers exceeds B whereas the residual entries are below B. This reproves the previously excluded differences locally at the original bin width without changing the integer certificates.

For dimensions 28 through 35, the independent duals use only masks in normalized bit positions 0 through 14. Their sum is less than 2^15 and every triple has minimum at most 2^14. Thus those masks need at most g₃(j−14)+(2^15−1)/2^j additional room. At dimension 36 onward, the fixed-shift estimate does not use any protected rank-three mask difference; retain g₃(36) for a fractional drop to three. The function g₃ in the arithmetic replay uses the separately verified finite widths through 18, the duals through 46, and the rank-three fingerprint tail from 47.

Write m_j for the greater of the local mask margin and g₃(j). If T_j is sufficient normalized physical room for a rank-four ray at dimension j, then

    T₃₆ = (rank-four fingerprint charge from 36) + g₃(36),
    T_j = c_j + max(m_j,T_(j+1))  for 7≤j≤35.

All inspected points and new starts are bounded by their stage's charge above the previous start. This recurrence provides sufficient room when dimensions skip ahead as well, since the T_j decrease with j. The file height4-tight-room.json gives exact rationals. In particular T₇<1.295, T₈<0.998, T₉<0.849, T₁₀<0.775, T₁₁<0.738, T₂₀<0.616 and T₂₈<0.137. Every dimension at least eight requires less than B of physical room.

## Checking each failed candidate

The search considers true forward and complementary rays or an explicit pair of distinct competing multisets. Start an alleged optimum from an actual coin B, A or, conditionally, 2B. If 2B is not a coin it still has the unique optimum {B,B}. Adjoin up to four distinct smaller binary powers in decreasing order, or up to three when the anchor starts with two coins. Before adding a power p the alleged predecessor has cardinality h, omits p, and its total is at least 2^h p; the available chain of powers through 2^h p lies below or at B. If this augmentation fails, the single-step lemma gives a whole rank-at-most-h ray at the new total. For h≤2 this is impossible unconditionally. At h=3 or 4 the program checks the exact corridor at its actual start and dyadic step. Induction therefore forces the displayed candidate to be the unique optimum. Its explicit distinct competitor has the same value and no more coins, a contradiction.

The independent verifier reconstructs the competing multisets from scratch, checks every intermediate omission, power-chain bound, and rational room inequality, and recalculates the stagewise maximum of prefix costs. It also tests that the identified and unresolved odd values are a disjoint exhaustive partition at each reported span.

| s | Odd normalized gaps | Excluded | Unresolved |
| --- | ---: | ---: | ---: |
| 11 | 1,024 | 1,024 | 0 |
| 12 | 2,048 | 2,048 | 0 |
| 13 | 4,096 | 4,096 | 0 |
| 14 | 8,192 | 8,192 | 0 |
| 15 | 16,384 | 16,348 | 36 |
| 16 | 32,768 | 32,278 | 490 |

The earlier THREE_DIGIT_CATALOG.md supplies all cases through s=10. The complete unresolved lists at spans 15 and 16 are in four-digit-check.json. The smallest unresolved odd value at either span is 19093.

## Lifting a fixed successful witness

Work in normalized units. Suppose a witness at B₀ with a given odd u succeeded, and let B' be any strictly larger power of two. Translate each distinguished high anchor by B'−B₀, keeping every small power fixed. Thus B₀ becomes B', A₀ becomes B'+u, and a tested 2B₀ becomes B'+B₀. Split on membership of this last value just as before. If absent it has the unique two-coin optimum {B',B₀}. Any original binary-only comparison used at least one B₀, since its sum was at least A₀; replace a single B₀ by B', leaving additional copies intact. A comparison using A₀ or 2B₀ translates its distinguished anchor only. All translated multisets still have the required values, distinctness and cardinalities. In particular A'=B'+u differs from B' and from B'+B₀. For a forward or complementary witness the difference u, its low bit, and the chosen next power are unchanged.

Every relevant start and predecessor increases by exactly B'−B₀, preserving the power-chain condition. If a particular initial room was a fraction v of B₀, its counterpart divided by B' is

    1+(v−1)B₀/B'.

For v<1 the fraction increases while its normalized dimension increases and the travel requirement decreases. For v≥1 it stays at least one. Every relevant rank-three requirement is below one, and after the first doubling every relevant rank-four dimension is at least eight, also requiring less than one. This proves the lifted witness. All odd u<19093 are excluded at span 15 by the successful table. Values at smaller spans were checked directly, and all larger spans follow by this translation.

## Replay

    python audit/tight_height4.py
    python audit/verify_four_digit.py 11 12 13 14 15 16

In the working checkout the same files are under publication-audit. The verifier expects the neighboring resume-basis and resume-departure directories in the saved layout and also supports the working layout under coin. Its output four-digit-check.json records the generator hash, the exact room-table hash, the full unresolved lists, and a witness hash for each level.
