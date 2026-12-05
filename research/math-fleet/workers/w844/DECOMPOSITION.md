# A247824 absolute prime-count bounds

The exact target is the fifth numerical group of the published counterexample to Sun's bound, registered as H4 by upstream PR #25375. The four local hypotheses preserve all five absolute bounds and both sides of the shortest interval. Each certificate is intended for an independent stock run. The parent will only be marked proved when all hypotheses pass.

| Group | Input to π | Required inequality |
| --- | ---: | --- |
| H1 | 28,006,150,079 | π ≤ 1,217,243,859 |
| H2 | 204,778,727,327 | π ≥ 8,190,661,670 |
| H2 | 555,157,672,301 | π ≥ 21,351,698,637 |
| H3 | 11,092,009,835,083 | 382,482,495,195 ≤ π ≤ 382,482,495,196 |
| H4 | 30,110,134,441,897 | π ≤ 1,003,670,521,508 |

## Method and provenance

Khai-Hoan Nguyen-Dang found the counterexample. The original ranked proof framework is due to the credited contributors on PRs #9315 and #25375. The numerical methods available for adaptation include @tushargupta-hy's PRs #188865, #167887 and #168753. Those submissions supply prime-count residues and checkable ordinary, semiprime, and special-leaf decompositions. Their reported check times are 420, 532 and 787 seconds, respectively. PR #125387 independently certifies the smaller rank at 10,425,579,253 via a wheel sieve and Meissel decomposition. Its original credits name VestigeClub, Physbuzz, Daniel Veljjanoski, rleshner and Genbox.

The five new endpoints require absolute accuracy. One way to recover an exact rank uses a modulus larger than each input and the bound π(n) ≤ n. The generic exact bit-count variant in #188865 also accepts modulus zero. The optimized small-modulus wrapper in #168753 explicitly constrains its bit stride to be between four and six. A direct substitution of a large modulus there is invalid. Research tracks kernel-certified numerical outputs separately from independently calculated test values.

The registered parent blob is `ef16c23edab3e656240a53630b59f6b570b7de88` on `9e59f3e49fd3bb7f11978a29a46051afc4966217`. W404's preceding selection audit preserves the original public filings and all-author source hashes at `4f402dd60dd501216758a83ad32648d3b2b90b40` in math-work. The work here concerns only these five absolute bounds.
