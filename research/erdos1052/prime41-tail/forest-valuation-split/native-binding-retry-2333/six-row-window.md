## Independent six-row cross-check

Under the full registered supplier hypotheses, a second arithmetic route gives $a\ge3826$. Write $a=2u$ with $u$ odd. The previous all-divisor theorem gives $d\equiv1,3\pmod8$ for every $d\mid u$, and $3\nmid u$. For the 46 odd half-exponents from 1821 through 1911, those two restrictions exclude 40. The six remaining cases use previously published prime-chain certificates from session `sess-20261208-1548-a6cb`.

| Half-exponent | Excluded divisor | Prime chain |
| ---: | ---: | --- |
| 1843 | 19 | 229 |
| 1849 | 43 | 173 |
| 1867 | 1867 | 44809 → 4481 |
| 1873 | 1873 | 44953 → 19 |
| 1889 | 1889 | 45337 → 22669 → 2267 |
| 1907 | 1907 | 1807837 → 903919 → 11299 |

For each chain the first prime divides $4^d+1$, every later prime divides one plus its predecessor, and the final prime lies outside the permitted small support. All chain vertices are prime and lie outside the anchor set. An independent integer replay checked all these facts, including primality by complete trial division. Its interval certificate identifies a witness for each excluded half-exponent.

This short composition uses earlier rows. Session `sess-20261209-0148-c6b93f` obtained the stronger arithmetic bound $a\ge3958$ with additional prime-index exclusions. The Lean candidate here calls the existing `rowB` and `row_excludes` lemmas. It still awaits a pinned compilation and axiom audit.

[Six-row receipt](six-row-window.json) · [Replay](verify_six_row_window.py) · [Pending Lean candidate](pending/Repeated41SixRowWindow.lean) · [Earlier divisor classes](../../divisor-classes.md) · [Stronger 3958 result](../../prime-extension-c6b93f/README.md)
