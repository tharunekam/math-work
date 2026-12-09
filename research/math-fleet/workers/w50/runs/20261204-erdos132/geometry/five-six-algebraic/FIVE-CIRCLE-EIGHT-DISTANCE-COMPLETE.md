# Five concyclic sites at the eight-distance cutoff

Let $X$ be a finite set of at least 17 points of the Euclidean plane that determines at most eight distances. If $X$ contains five concyclic sites, then two distinct realized distances each occur on at most $|X|$ unordered pairs.

The earlier six-concyclic and four-collinear results settle configurations containing either of those structures. In the remaining case the marked circle contains exactly five sites, and every line contains at most three. Classify the marked sites by the number $q$ of distances among their ten unordered pairs. The full ambient palette gives $q\le8$.

| Internal distances | Ordinary proof in the W50 geometry directory |
| --- | --- |
| At most 3 | `five-low-chord/all-low-chord-complete.md` |
| 4 | `five-intermediate-chords/four-chords-complete.md` |
| 5 | `five-intermediate-chords/five-chords-complete.md` |
| 6, isolated or one parameter | `five-intermediate-chords/isolated-angular-models.md` and `five-intermediate-chords/six-one-parameter-complete.md` |
| 6, two parameters | The two complete arithmetic calculations below |
| 7 | `five-circular-high-chords-outcome.md` |
| 8 | `five-circular-eight-three-final/COMPLETE.md` |

The six-chord cover has seventeen isolated terminals, eight one-parameter terminals and two two-parameter hosts. The isolated and one-parameter cases already have their required bounds. For the two remaining hosts all unit phases are allowed, subject only to five distinct pins and exactly six old chord lengths.

| Quantity | Reflected host $1,u,u^{-1},v,v^{-1}$ | Adjacent host $1,u^{-1},u,v/u,v$ |
| --- | ---: | ---: |
| Calibrated records required outside the weak bisectors | 10 | 6 |
| Signed record indices | 2,640 | 2,280 |
| Distinct rational norm components | 1,054 | 1,160 |
| Representatives under integral pin symmetries | 288 | 593 |
| One-component cases requiring additional treatment | 5 | 26 |
| Possible first-trace irreducibles | 14,626 | 37,927 |
| After static real and prime exclusions | 333 | 599 |
| After additional targeted prime witnesses | 114 | 158 |
| Terminal certificates | 115 | 158 |
| Signed real first/second bindings in the terminal work | 4,460 | 19,216 |
| Primitive-field checks | 576 | 641 |
| Uncovered first traces | 0 | 0 |

A noncentral observer off the pin bisectors has five distinct spokes, with at least three on old distances. On a bisector with four or more distinct projection levels at least two levels are old. The old lengths and the designated positions uniquely determine either type of observer. There is one remaining axis in the reflected host, and it already contains pin 1. On the adjacent host there are two such axes. At most two or six additional sites, respectively, can lie on their union. Thus seventeen sites require the numbers of calibrated observers in the table. The preservation of projection levels is proved in `CHORD-BISECTORS.md`, with a separate stock Lean 4.33.1 receipt for the character-lattice implication.

Each normalized counterexample lies on a representative of a signed norm component. Intersection with a second component gives the mixed trace supports. A single component carrying enough calibrated records is analyzed by the distance equalities on all subsets of the required size. The reflected pure rows cover 44,762 choices. The 23 nonvertical adjacent rows cover 1,464 choices. The three vertical adjacent rows give 1,724 more choices in the reversed projection and independently yield 16,282 signed phase bindings over first-phase orders 4, 6 and 12. The optional non-representative reflected vertical factor is also checked in the reversed projection.

All first-trace irreducibles pass through real and projective prime screens. The projective calculations include non-integral second phases, roots at zero or infinity, and poles in the Cramer reconstruction. Subsequent exact fixed-angle calculations support each word in its signed algebraic embedding. Some first fields are eliminated directly by canceling provably inadmissible character factors before specialization. The original signed norm cap and the necessary record groups still apply after this monic division. The 115 reflected terminals include one trace subsequently excluded by a later prime witness.

In the adjacent calculation, 18,416 signed bindings fall below the population threshold by interval arithmetic. Another 159 have collapsed pin data. The remaining 641 receive primitive-field checks. On the three vertical fibers, only two six-observer selections satisfy the population threshold, and each already uses the complete eight-value palette. Trilateration against three pinned sites, followed by exact checking of all distances, gives a maximum of fourteen sites in both banks. Outside the separately certified vertical fibers, the 611 checked fields comprise 535 inadmissible pin palettes and 76 admissible ones. The latter admit at most four simultaneous calibrated observers. The reflected arithmetic is recorded in `REFLECTED-COMPLETE.md`.

Consequently both two-parameter six-chord hosts have order at most sixteen under the stated reductions. This completes the final entry needed in the internal-distance classification and establishes the theorem.

The complete cutoff is an ordinary computer-assisted proof. The two native Node receipts are `aggregate-native-0.json` and `aggregate-native-1.json`. The separate kernel-checked Lean declarations for axis preservation do not certify the complete numerical classification.

## Replay

From this directory, run the two assemblies and the vertical inventory check.

```sh
node complete-host.js manifest-0.json
node --max-old-space-size=230 complete-host.js manifest-1.json
python replay-vertical.py
```

For either manifest, the `factors`, `pure`, `mixed`, and `terminal` stages of `replay-fields.py` reconstruct the defining norm factors, their orbits, the curve/intersection obstructions and the signed finite fields. The `static`, `adaptive`, and `qualifiers` stages of `replay-primes.js` reproduce individual finite-field rows. Each stage can be limited to a half-open numerical range. The full recomputation of the three earlier vertical fibers uses `python replay-vertical.py --recompute`. The Python arithmetic uses python-flint 0.9.0.
