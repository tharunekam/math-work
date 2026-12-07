# A larger obstruction to the period-two mass floor

The sponsor defines a G word by three tests. The initial bit is white, each odd bit is black, and two consecutive even readings cannot both be white. Its published seven-spike theorem gives arbitrarily long words with excess 9, or 8 with an even horizon. These definitions and the propagation theorem are from WolframInstitute/Rule30PrizeKit, commit `86e18fa1a764f0b208cb6de174422dfcc345dfdd`. The exact Git blobs are `5b8c330b427ffa7e91246b43f84fc310b6f88872` (Rule30PeriodTwoMass) and `0e280ae49ea009573a6035864f8240c64ab96ae3` (Rule30MassCounterexamples).

For the original row constructor `Suffix.row 27211 (2^17)`, the first failed G test is at 190519. The row has 27214 black sites and fits below 190518. This gives excess 21 at the odd horizon, and 20 at the preceding even horizon. The sponsor's `suffix_word_multiples`, `suffix_fits`, and `suffix_weight` propagate both base words to arbitrarily late horizons. The exact original Lean proof of the strengthened statement is in preparation.

Run `node verify-gword.mjs` to reproduce the full integer evolution and an independent compact moving-front calculation. They check every physical time step in these four cases. The two smaller odd-clock candidates fail the even-time hypothesis. The unrestricted mass floor and the single-seed center question are open.
