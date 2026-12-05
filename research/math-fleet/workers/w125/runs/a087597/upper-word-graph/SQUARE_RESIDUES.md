# All-width exclusion of upper words over six four-digit alphabets

A witness to the registered A087597 H2 cannot have an upper block whose digits all belong to any of the following alphabets. The width, high prefix, lower block and insertion position are unrestricted.

- {0,3,6,9}
- {1,3,6,9}
- {1,4,6,9}
- {0,3,7,9}
- {1,3,7,9}
- {1,4,7,9}

This strengthens the forced-rotation argument in `RESULT.md`. Its enlarged graph includes 57 pointed words at width two, 358 at width three, 2,577 at width four and 333,081,712 at width ten. The widths illustrate the graph's size. The family exclusion applies at every width and complements the independent screening of all blocks through width 100. The input here is the upper block of a proposed sufficient construction. These exclusions do not determine whether the catalogue set is infinite.

## The exact residues used by the descent

Write 10ʷ−1=S f² with S squarefree. Modulo ten we have 9≡S f². The two factors are prime to ten. Checking the four units modulo ten shows S≡1 or 9. Consequently the only units digits of 2S times an integer square are 0,2,8, while those of 5S times an integer square are 0,5.

Use the X',Y quantities of the preceding rotation proof. Since X=10X', their square classes are opposite. Thus the pair of units digits (X',Y) belongs to
`{0,5}×{0,2,8} ∪ {0,2,8}×{0,5}`.
For a current shared units digit b, a next cyclic digit a and a next head digit c, the pair of residues is

```
(a−c mod 10, |a−b|−|c−b| mod 10).
```

Mark the transition b→a as forced if no c different from a satisfies this necessary residue test. For a positive one-digit head b the residue pair is instead (a,|a−b|). Keep the forced transition if this terminal pair is impossible, or if b=0 so a positive one-digit head cannot end there. As proved in `RESULT.md`, stripping is exact when c=a and preserves both original coefficient identities up to the prescribed exchange of square classes. Thus any cycle made up of the retained transitions excludes its block at all positive head lengths.

For the first alphabet there is also a direct check. The earlier parity argument shows a disagreement could only be a reflection c=2b−a in the class where X' is 2S times a square. Since X' then has units digit 0,2 or 8, a nonzero reflected jump within the alphabet of decimal digits can have magnitude only 1 or 4. In fact its magnitude is at most 4 and must be a nonzero quadratic residue modulo five. Digits in {0,3,6,9} have nonzero separations 3,6,9, so none permits this reflected disagreement. At the one-digit endpoint, a nonzero next alphabet digit is 3,6 or 9 and cannot be the units digit of X' in either class. If a=0, the positive starting digit b is 3,6 or 9 and becomes the units digit of Y, again impossible.

The six displayed alphabets are precisely the inclusion-maximal vertex sets on which all ordered pairs, including loops, are retained in this graph. For each one, every pointed upper word is a closed walk. More general cyclic words using other ordered combinations of digits are included in the graph and counted by the traces in `mod10_certificate.json`. Run `node verify_mod10.js` to reconstruct all digit residue sets, inspect all 1,000 triples, enumerate the maximal alphabets, and replay the trace counts directly through width five and by integer matrix powers through width 24.
