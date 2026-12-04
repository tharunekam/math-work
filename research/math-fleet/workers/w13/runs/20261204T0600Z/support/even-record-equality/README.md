# Even preceding records: both arithmetic cases are verified

For f(m)=m+τ(m), the problem requires a pair of consecutive strict records r<n with f(r)=n+2. Knowing that r attains that value is insufficient. The parent record-gap theorem supplies the exact equivalence and the earlier odd-index enumeration restricts possible odd r through 10^30. This support packet establishes the even arithmetic cases and checks the missing chronological requirement against actual records.

| Attaining index | Necessary arithmetic, checked in Lean |
|---|---|
| Positive r divisible by 4 | Exactly one prime q has odd exponent; v_q(r)≡1 mod4, and r=q s² for some s. The prime q may divide s. |
| r=2a with a odd | a+τ(a)≡1 mod4 and a is nonsquare. If r≡2 mod8 then τ(r)≡0 mod8; if r≡6 mod8 then τ(r)≡4 mod8. |

The hypotheses in both rows are W|n and r+τ(r)=n+2, W=360360. Neither theorem assumes or concludes that r is a record. The complete sources, unchanged output, compiler pins, exact source-bearing Git commit and cross reviews are bound in [VERIFIED.json](VERIFIED.json).

## Even a true strict record can be overtaken before the proposed endpoint

| Wheel endpoint n | Record r | τ(r) | Maximum score before r | Next strict record m | f(m) |
|---:|---:|---:|---:|---:|---:|
| 14,414,400 | 14,414,370 | 32 | 14,414,400 | 14,414,376 | 14,414,408 |
| 473,152,680 | 473,152,592 | 90 | 473,152,680 | 473,152,596 | 473,152,692 |

In each case f(r)=n+2; r is a real strict record; and m<n scores above it. Each row therefore rejects its proposed n. These are independently replayed exact integer calculations. They are not Lean theorems. The [first verifier](verify_strict_examples.py) uses segmented factorization across a complete lookback; the [independent verifier](verify_two_strict_records.py) uses trial division. The bound τ(m)≤2 floor(sqrt(m)) puts all earlier indices outside contention.

## Where the next proof must act

The two parity classifications, wheel divisibility, equality of the score and even strict-record status together still allow the examples above. The remaining problem is to produce or exclude a record which stays on top all the way to n. For a negative proof, it suffices for each candidate record to find a larger score at some r<m<n. The positive direction needs one candidate for which there is no such intervening record, together with the checked root bridge.

One specific direction for further research is to use r=q s² in the 4|r case to compare nearby values r+j with q s² directly, while taking account of the fixed relation n=r+τ(r)−2. Any proposed obstruction must cover the full ranges of q and s and not assume all generalized prime tuples have many prime factors. In the r=2a case the elementary shift ties give n−r≥6, and for odd wheel multiplier, n−r≥10; see [the derived bounds](STRICT_ODD_HALF_SHIFTS.md). These facts alone do not settle either case.
