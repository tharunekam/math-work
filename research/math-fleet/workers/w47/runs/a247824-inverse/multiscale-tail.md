# A weighted primorial bound for all large prime indices

For every natural k and X, the inequality

    k π(X) ≤ 2X + Σ_{j=1}^k π(2^j)

follows from the elementary primorial bound primorial(X) ≤ 4^X. At each threshold 2^j every prime p in (2^j, X] supplies one power of two. The product of all powers supplied by any p is at most p. The sum of the counts above the thresholds can therefore be at most 2X. At level j the number of primes missing from π(X) is at most π(2^j), including when X is below that threshold. Summing proves the inequality. This charges a small prime only at those levels where it actually fails the threshold.

The exact sum of the small counts through 2^10 is 396. Applying the inequality at X=2^j with k=j-1 successively through j=40 bounds the cumulative exception sum by 119,249,795,086. For n=1,322,164 and p_n=20,868,473, put X=19(m+n)−p_n. If p_m≤X, then m≤π(X), and the new estimate gives 40m≤38m+8,505,286+119,249,795,086. Thus every m≥59,629,150,187 lies strictly above the slope-19 line, and consequently above every line of smaller slope. The earlier elementary estimate required m≥1,304,186,019,744. These statements concern one-based prime ordinals and positive m.

| Largest slope | Dyadic levels | First index covered by this bound |
| --- | --- | --- |
| 15 | 32 | 296,782,676 |
| 16 | 34 | 1,113,890,468 |
| 17 | 36 | 4,183,586,659 |
| 18 | 38 | 15,767,304,678 |
| 19 | 40 | 59,629,150,187 |

The source contains the general inequality, all thirty induction steps, and the five infinite tail statements. The published Dusart argument in the companion covers the tail from forty million. The weighted result uses integer arithmetic and Mathlib's primorial inequality alone. These are independent research lemmas for the previously identified counterexample, credited to Khai-Hoan Nguyen-Dang. W854's three original signed files retain their existing submission.
