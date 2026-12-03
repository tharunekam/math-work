# First departures through normalized binary span ten

Write B=2^k, A=B+Qu for the first nonbinary coin, with u odd and B/Q=2^s. Under the root assumptions and the paper rank-step and order-two lemmas, all first departures with s≤10 are impossible. This finite classification is uniform in the common scale Q. It leaves the root problem open.

## The quantitative input

The order-two obstruction and RANK_STEP imply that any actual coin C≥B with an appended set of at most two distinct powers below B is the unique shortest multiset for its total. Suppose a candidate formed by C and three distinct lower powers fails. Delete its smallest power p. The remaining candidate is shortest, has rank three and omits p, and the original total N now has rank at most three. The rank step therefore gives f(N+tp)≤3 for all t≥0. The scale condition 8p≤B follows from the three distinct powers below B.

For each normalized dimension j≥7 let G(j) denote the upper bound on total travel to rule out such a ray before 2A. The companion RANK_THREE_TRAVEL.md proves that an impossible covering window of W sites costs at most (W+2)B/2^j, that the dimensions strictly increase, and that the polynomial tail from j=22 costs exactly 93203/1048576 times B. Use the ten exact search widths at j=7,…,16 in span-seven-replay.json, the two integer-dual rows in span-seventeen-eighteen-duals.json, and the three rows at j=19,20,21 in ../coin/resume-basis/height3_dual_rows.json. At each j omit all earlier terms. This gives

    G(7) = 1638829/2097152 < 0.782.

The two new dual rows use, respectively, (W,d,shift,price,denominator,upper bound)=(19500,512,0,27,1,19479) and (21500,512,0,29,1,21491). The general integer dual, its intrablock pair bound and its replay are described in ../coin/resume-basis/HEIGHT_THREE_CORRIDOR.md. These rows and the three existing rows were independently reconstructed in verify_three_digit.py. The ten C++ rows were rerun on an immutable snapshot of the tracked source, with identical node counts. No exact backtracking at dimension 17 or above is required for this version.

Whenever B≤N and (2A−N)/B>G(log₂(B/p)), a failed such triple gives a contradiction. The bound applies to arbitrary phase, provided the dimension is at least seven. Rank at most two needs no corridor restriction.

## The finite tests

All computations are in units of Q. At fixed s and u the code chooses one of the following witnesses.

* A forward or complementary ray has height at most three. Its start is A or B+P, where P is the least power larger than u in normalized units. For a height-three ray the code checks the exact remaining corridor.
* An actual base B or A with a mask of at most three distinct smaller powers admits a different payment with no more coins. The alternative uses the opposite base or a wholly binary multiset. For a mask of size at most two this contradicts the protected optimum. For a three-element mask this gives the ray above and the code checks its actual start and step.
* Some gaps are split on whether 2B is a coin. If it is, it is an additional actual base and the same protected-mask test applies. If it is absent, the unique optimum for 2B is {B,B}. For a lower power p with 4p≤B, the rank step and the order-two obstruction force {B,B,p} to be optimal. Consequently a different payment with no more coins invalidates either {B,B}, the protected three-term candidate {B,B,p}, or a four-term candidate {B,B,p,q}. In this last case the predecessor obtained by deleting the smaller bit has rank three and omits that bit, and the code checks the corresponding corridor.

The generator uses explicit canonical binary payments (with repeated B when necessary). All reported competing multisets have equal value, are distinct, and use only established denominations in the branch. The independent verifier rebuilds those multisets, verifies their lengths and exact values, and checks every rational corridor inequality. Failed searches leave the gap unresolved.

| s | Odd gaps tested | Gaps excluded | Unresolved |
| --- | ---: | ---: | ---: |
| 7 | 64 | 64 | 0 |
| 8 | 128 | 128 | 0 |
| 9 | 256 | 256 | 0 |
| 10 | 512 | 512 | 0 |
| 11 | 1,024 | 1,010 | 14 |
| 12 | 2,048 | 1,923 | 125 |
| 13 | 4,096 | 3,489 | 607 |

The fourteen unresolved odd gaps at s=11 are 1189, 1317, 1321, 1355, 1357, 1363, 1365, 1429, 1451, 1619, 1621, 1685, 1707 and 1709. The independent direct pair-mask exclusions for all s≤6 are in RANK_STEP_AND_STARTERS.md. The full coverage statement through s=10 combines the two results.

The lighter special verification for s=7 uses only stages 7 through 16 and the polynomial tail from 17, with total travel 12541/8192 times B. The five gaps missed by the two-digit test have forward, complementary or three-digit witnesses at normalized starts 201, 224, 224, 261 and 256, respectively. Their least room is 197/128 times B. In the u=101 branch, 2B+4+1=A+32 in normalized units; the distinction between membership and absence of 2B is essential.

Independent replay:

    python publication-audit/replay_span_seven.py
    python publication-audit/height3_mid_dual.py
    python publication-audit/verify_three_digit.py 7 8 9 10 11 12 13

The machine record is three-digit-check.json, including the generator and per-stage witness hashes. The mathematical reductions are paper arguments and the finite programs are independent executable checks, without a Lean theorem for this catalog.
