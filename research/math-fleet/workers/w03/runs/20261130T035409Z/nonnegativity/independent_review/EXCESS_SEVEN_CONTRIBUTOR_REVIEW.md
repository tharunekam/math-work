# Exact-artifact consistency review of the excess-seven corollary

**Verdict: the frozen corollary accurately states and proves the proposed extension.** The source is `EXCESS_SEVEN_COROLLARY.md`, SHA256 `292e0a0223ca417300a357f169fb12d897a0c4dd4b819312470f18be656091c9`.

This is a **contributor consistency review**, not an additional independent proof review: this reviewer supplied the adjacent-factorial grouping idea. The report's author independently checked that idea and wrote the separate corollary. The parent reviewer can supply an additional independent approval. The attribution in the artifact correctly distinguishes these roles.

The full table has all fifteen partitions of excess seven, distributed as `1,3,4,3,2,1,1` patterns for one through seven non-one parts. The displayed row values and grouped coefficients match the arithmetic previously derived. The only negative group is `B_4=-29/155520`; `B_5=37/41472` is positive.

For even `r>=6`, combining the fourth and fifth terms gives numerator `B_4+(r-4)B_5`, which is at least `B_4+2B_5=497/311040>0`. All other occurring coefficients are positive. For `r=4`, the third and fourth terms have the same denominator one, and their sum is `2383/155520>0`. This proves positivity once the generic moment formula is justified.

For `r>=8`, a one is present because the excess is seven. At `r=4,6`, the totals are the primes 11 and 13. The greatest common divisor of at least two positive parts divides their prime total and is strictly smaller, hence is one. Therefore every prime has a part of valuation zero, which is precisely the local condition needed for the same generic moment formula; a literal one is not necessary. Terms with more non-one parts than `r` are omitted, so no negative factorial appears. The remaining `r=2` case is the separately proved quadratic theorem.

The exact exceptional sums `45013/1088640` and `9281/1741824` agree with the grouped formulas. The certificate's checks of all fifteen row values and the 25 exceptional partitions supplement the complete argument; they are not the reason the result holds for every even cycle count.

The combination with the prior theorem yields positive components for even `r>=2` and all excesses zero through seven. It also yields positivity of the complete coefficient for indices two through eleven: every nonquadratic component there has excess at most seven, and the quadratic component is always positive. This does not imply the complete nonnegativity conjecture at arbitrary indices or positivity of every component at larger excess.

The previous frozen reports remain unchanged, and their weaker sufficient excess-seven thresholds remain true. No source changes, numerical sweep, Lean execution, novelty assertion or remote mutation was performed for this consistency review.
