# A capped thirteen-site configuration from its twelve-site deletions

Suppose thirteen planar sites have at most six distance values, each represented by at most fifteen unordered pairs. Assume their twelve-site deletions belong to the fifteen listed equality words. The following argument uses only the twelve-site catalogue and the geometric rigidity of the final cyclic word.

There are 78 unordered pairs, so at least six values are necessary. Hence precisely six values occur. Their frequencies will be denoted \(f_c\). Every deletion still has frequency at most fifteen. Among the checked twelve-site words there are only two frequency profiles with that cap, counting a missing hue as zero.

| Type | Six multiplicities | Candidate equality words, zero-based |
| --- | --- | --- |
| U | 11, 11, 11, 11, 11, 11 | 12 and 14 |
| D | 6, 12, 12, 12, 12, 12 | 13 |

For a fixed hue, summing its surviving frequencies over all thirteen deletions gives \(11 f_c\), because each original edge avoids eleven vertices. In every deletion the six surviving frequencies are congruent modulo six. Consequently \(11 f_c\equiv 11 f_e\pmod 6\) for every pair of hues. As eleven is invertible modulo six, all global frequencies are congruent modulo six.

If every deletion were D, each deletion count would be divisible by six. Thus every global count would be divisible by six and, under the cap of fifteen, at most twelve. Six such counts cannot total 78. A U deletion therefore exists, and every global frequency lies between eleven and fifteen. All these integers have different residues modulo six. The frequencies must all coincide, and hence all equal thirteen.

A vertex with a U deletion has degree two in every hue. A vertex with a D deletion has degree seven in one hue and degree one in the other five. In the unique D word, index 13, each old vertex has monochromatic degree at most two. If deleting \(v\) gave D, every other vertex could have degree at most three per hue after adding \(v\) back. Thus they would all have U deletions and degree two in every hue. In the alleged seven-fold hue, those twelve vertices would contribute 24 to a total degree of 26. The remaining vertex would have degree two as well, a contradiction.

All deletions are U. Word 14 cannot occur, since its center has all eleven incident edges in a single hue. The only remaining word is the punctured regular thirteen-gon, index 12. Every old vertex has degree one in exactly one hue and degree two in the other five. Reaching degree two uniquely fixes the incoming star, indexed in the original vertex order, at `531220134054`. Interleaving these twelve digits with the old lexicographic upper triangle gives exactly the catalogue regular-thirteen word

```
001232451435103242154535453430221544303212350141020541120125031520132304340554
```

Its thirteen-point physical realization is therefore regular. Applying the two-endpoint overlap argument to a fourteen-site one-rare configuration with seven distances requires only the twelve-site equality-word classification.

An independent marked-extension calculation used only the minimum and maximum counts of the twelve-site deletion vectors. Exactly 4,484 of 92,820 incident-frequency vectors pass the global cap. Thirteen pass the individual vertex tests. Requiring each hue's incoming count to fit its possible and forced vertices leaves precisely the displayed assignment. Full deletion histograms give the same figures.

The modular argument uses the [native canonical deletion-sum theorem](https://github.com/tharunekam/math-work/commit/8e69f6ed030e33a2d51ec7af957793599f6367be). The literal [regular-thirteen orbit proof](https://github.com/tharunekam/math-work/commit/c36c4f334b1b4e45944b040e7dd0cc38812367aa) is a separate stock-checking target. Geometric coverage of the fifteen lower words remains a formal hypothesis.
