# The corrected finite join at orders 51 through 99

Consider Dᵢⱼ=|i−j| and Aᵢⱼ=f(|i−j|) for a permutation f of the positive distance bands with f(0)=0. Put L=Σ_d(f(d)−d)² and q=L/n². The corrected finite certificates give log(per A/per D)≥q/256 for each 51≤n≤99. Combined with the middle and upper joins the same inequality holds for every n≥51. The identity gives equality; for a nonidentity L is a positive even integer and the lower bound is positive. This is a mathematical statement supported by finite ordinary programs and their proofs. The original Lean goal over every dimension still requires additional finite dimensions and formal proof.

The source snapshot is W853 commit c247d3ea744c31a064b4f4bf506dffd5758a732f. Group names below refer to research/math-fleet/workers/w853/research-notes/asymptotic/. The final input data and production kernel IDs are also in ledger.json. Earlier numerical outputs from before the two repairs are historical only.

## Smallest discrete premises at n=51

At n=51 the low, graph, direct and continuous arguments meet at consecutive admissible energies. The new independent calculation replays 19 low shells and directly verifies the six previously inherited assignment graphs. In particular the incomplete historical check at L=52 is no longer involved. Every other n51 graph (50,54,56,58,60,62,64), its scalar thresholds, and every direct shell 66–140 were already independently recomputed. The retained graph inequalities price the same displacement penalty L/(256·51²). For direct normalized bounds the factor after removing that penalty is exp((gain−1/256)q).

| Even L | Actual coverage |
|---|---|
| 2–30 | Fifteen fresh normal coarse calculations. Minimum slope slack 49,315 millionths, at L=30. |
| 32–38 | Four fresh ordinary local calculations, with empty failure sets. Minimum slack 46,667 millionths, at L=38. |
| 40,42 | Current boxes equal the original boxes. New complete searches have no remaining leaves. |
| 44,46,48,52 | New complete searches use the corrected exceptional boxes themselves. Every surviving leaf passes the fixed-law inequality. |
| 50,54,56,58,60,62,64 | Original corrected portable graphs independently replayed, 7/7, along with 7/7 scalar thresholds. |
| 66–78 | Seven direct variant comparisons independently replayed. |
| 80–140 | Thirty-one full-variance direct comparisons independently replayed. |
| From 142 | 142/2601>.054. The reflected comparison covers .054 through .126, static shelves .126 through .180, and the reflected scale ladder starts at integer L=468≤.180·2601. |

For the new graphs use the original past-Gram coordinate, the source in past-assignment.js, paired with the same local price. Let i be a band assigned at a graph edge, let p be its prefix displacement sum, and let k be the *post-edge* energy/window key. If i=n−1 the reward is zero. Otherwise the ordinary past-Gram upper reward is exactly

    ceil(5 [g.diagTwice[i] p² + L g.off[i] p − pg.correct(i,k,p)] /(6 n²)).

The source computes the same prefix p from the occupied sliding window. We attach this value to every edge ending at k, use exact signed integer division, and check the result fits the Int32 array. All feature, direction and suffix calculations after that substitution use the existing portable exhaustive graph. For 44,46,48,52 the new boxes are read from containment.json. For 40,42 the matching current and old boxes are explicitly compared. The published containment verifier independently recomputed the underlying ordinary and current local specs and price arrays and verified their exact equality. The new graph uses the legitimate *ordinary* past reward throughout, without substituting the optional edge-Gram improvement. For the graph proof of each box, its conservative linear inequalities hold for any actual permutation remaining after the scalar bounds. Dynamic programming maximizes each nonnegative linear combination over all suffixes; a cut is valid when any required combination exceeds that upper bound. Plane directions and fixed-law inequalities are valid for all permutations, so using the direction array originally generated at energy 56 is legitimate at the six tested energies. No affine or strict-prefix rules are used here. The replay accepts a terminal only upon checking the strict log-gain target. All nonempty terminals passed with the first fixed-law anchor.

| L | Active boxes | Visited prefixes | Terminal leaves | Minimum log lower in 10⁻⁷ | Failures |
|---:|---:|---:|---:|---:|---:|
| 40 | 3 | 12 | 0 | no terminal | 0 |
| 42 | 7 | 51 | 0 | no terminal | 0 |
| 44 | 10 | 3850 | 91 | 88202 | 0 |
| 46 | 14 | 28729 | 1631 | 88013 | 0 |
| 48 | 16 | 173529 | 14879 | 68821 | 0 |
| 52 | 16 | 1170992 | 103256 | 38169 | 0 |

All 193 planes and 256 nonnegative support directions were evaluated at each energy. The running path bounds are below 8.4×10¹⁴, within the exact-integer range of binary64. Each nonempty minimum m satisfies 256·2601·m>10⁷ L. At 52 this direct proof reaches 103,256 corrected terminals and eliminates reliance on the former 513,439-leaf graph and its historical signed prices. Roots of the remaining n51 graph and threshold replays are cf63555cfd8247fb46bae7b138c1bf461df69413, 315aee89b1e25707da3d8c8ddbe7dc76627bdbcb and 085afc56482ff73fca573c1b7ddb9aa21d452216. The ordinary corrected production tree is 9bd2163ce6e4691c895c1f7755d9e0dda89f32f5. The actual kernel adapter is 893ce7e423c835c53f77d01e2c3d08e9114d7ac9; the bundled source and both repairs are pinned by 36c2abf205bc6d693ea95fc317388581031570a4.

## Discrete-to-continuous coverage at 52–60

| n | Complete finite even L | Following comparison |
|---:|---|---|
| 52 | 2–146, 73 values | 148/52²>.054 |
| 53 | 2–150, 75 values | 152/53²>.054 |
| 54 | 2–156, 78 values | 158/54²>.054 |
| 55 | 2–162, 81 values | 164/55²>.054 |
| 56 | 2–168, 84 values | 170/56²>.054 |
| 57 | 2–168, 84 values | Dedicated odd reflected comparison from 170/57² to .054 |
| 58 | 2–76 small, 78–164 corrected direct | 166/58²>.049 |
| 59 | 2–76 small, 78–186 corrected direct | 188/59²>.054 |
| 60 | 2–76 small, 78–194 corrected direct | 196/60²>.054 |

All following reflected orphans, static shelves and upper scale-floor results are dimension-specific as recorded in the source packets. At 52 the strict local cases reach 48. For 50–82 the recalculated boxes are contained in the fixed numerical graph boxes; for the nine even L=50–66 the preserved graph terminal lower bounds are required, and for 68–82 the scalar comparison handles the boxes. The 84–120 reflected and 122–146 ordinary direct sectors follow. The n52 production tree 1b27ee1a7dd86672342d371ebb23dce464383dbc binds its repaired kernel b17d0c08fb5ffc5127c72bdb9865ee59bd5ffb7d and replay c54da86bfa094f7035da4a6eaf330f4933a912dc to the finite ledger b672ca681af5a9512f160c158789a1ba2b7e807d.

At 53 through 57 the five counts total 402. The only required nonempty special graph at 53, L=58, has 3,424 leaves and 76 planes, all with strictly positive margin; the L=60 locally admissible region passes the direct comparison. Each regenerated kernel includes the unit variance product for the connected dumbbell and separates signed operator and unconditional positive Fourier bounds. Generated engine 077aa2802310dd48053eeaa3445872e46246bf3e and its setup source b5a0138aa016664863f5ac12391eac7110555a6e are in tree 7db057fcfcc2eb747c466a62e63ee9b0340c81fc. The 55,56 cached-input and 57 full-input supplementary normal results are in 967e143fc4bbb3c265abe8457785f0b4cbdd117c. Some redundant full-input native runs had not completed at the cited snapshot; their status is independent of the recorded mathematical coverage and the exact fresh component replays.

At 58–60 the full normal entry f249909352b1b9fc5d4d5d8fbecd35d626f9eb0c runs corrected-lattice.js 88dc450bc1bb4c3fb2cc5fcc07573883e0b331bb in the original domain. The lower energies use the original small estimator. For 58 the two fine cells and at 59 the terminal signed cells use the dimension-independent fifth-order signed matrix inequality with *current-order* input caps, without using the conditional signed norm inside the positive Fourier block. Tree 737458043537bd3eb12646188af2a257bd83edfc contains the full corrected group ledger bac6646ea36d9bd094771180f4bf5aad51c387ad. Each group extends from its low to high even energy; internal rational bounds cover the grouped energy interval.

## Remaining order groups

For 61–69 the corrected common kernel is 014c70a08730d13ba3c2c4dee0081d6c5117e6d5. The four repaired production entry modules and source SHA-256s are in manifest 800fd17d8c46f0179f7a5831a41aaa57f8f12a23. Their complete root replays are in 38ff2bc64480df3c2c7a8e34881116d99dfa78cc. In the signed entry expansion the connector between two loops carries the full product of their centered deviations. In a conditional positive block the unconditional absolute-Fourier Schur bound applies. The small-sector alternative that uses |G| for a real signed increment G has |||G|||F=||G||F and ||X^(1/2)|G|||F²=tr(XG²); those are facts about the spectral absolute of the signed matrix. They do not place the same norm on the Fourier majorant. For a positive common marginal C, second-eigenvalue estimates may compress it onto the orthogonal complement of the top natural odd eigenvector; the even sector remains separate. This is the min–max principle and applies to the actual PSD marginal. In the 70–89 medium diagrams the quarter factor uses the *full ranges* of two nonnegative even-loop diagonals. Its justification is Var≤range²/4. The corrected 61–69 estimator instead starts with variance bounds, so its multiplier there is one.

| n | Low signed region | Corrected direct medium and threshold | Upper region |
|---|---|---|---|
| 61–63 | Through .022 | [.022,.054], 1.192915 > 1.192850 | Reflection from .054, static from .126 |
| 64 | Through .022 | Even L=92,…,196, covered by [.02246,.04786], 1.1928674 > 1.192755 | Even reflection from .048, static from .126 |
| 65–66 | Through .023 | [.023,.054], 1.1928711 > 1.192728 | Reflection from .054, static from .126 |
| 67–69 | Through .02040 | [.02049,.054], 1.1928094 > 1.192675 | Reflection from .054, static from .126 |
| 70–79 | Through .024 | [.024,.052], minimum 1.193866 | Reflection from .052 to .126, then static |
| 80–89 | Through .033 | [.033,.075], 1.1928593 > 1.19241 | Reflection from .075 to .126, then static |
| 90–99 | Through .032 | [.032,.075], 1.1939277 > 1.1923 | Reflection from .075 to .126, then static |

At 64, (0.022,0.048)·4096 contains even 92,…,196. For 67,68,69 multiply the gap (.02040,.02049) by n². The resulting intervals are (91.5756,91.97961), (94.3296,94.74576), (97.1244,97.55289); none contains any integer. For 70,80,90 the normal-entry records are 3385e3ed44cfdd040ab420a288189f6ea17dde90, 625a09594d1007eddb4af8b045f4ff21ce115849, 30d922f841eea43e3ac71c71286ae61d5067205a. Their refined majorant derivations are f13ccc4f21ea1cfc386e7851380c5aad4aa81964, 33118fb71daf4fe3a95dd6db5fd1c90e73ef5d52, a8417f5fc4450465727b64bda633a2d1e0fb941d and e2fea680d36e353fb3362dd5fca06b4c55077ffd. The lower finite-site correction proves the shape input at all caps for 51–57; its independent integer replay is 772ea45c7df7c693486843f4eaf7ff2bb56836db. The 58–99 site comparisons and the reproducible finite-scale enclosure are in fad2be50c180fa7d4a2b52395464054e511f3fa7 and e5cbd0efb02f5f48d92fa0d8a8e5f4659aba83ac. No .0001 continuous-profile error is assumed below order 100.

## Reproduce the new tests

Set DIR to the 51 corrected production directory from W853. Run `node replay-low.cjs "$DIR"` and `node replay-past.cjs "$DIR"`. The latter also accepts individual energies, for example `node replay-past.cjs "$DIR" 40 42 52`. Both loaders check the Git blob hash of every raw source against the pinned snapshot and decompress the published inputs if needed. The two scripts reproduce all new rows in ledger.json. Replays of the other energies and orders use the pinned production commands named above.

The full-order gap at the cited branch snapshot is 27 through 50, with substantial partial results. Branch STATE lists the lower dimensions through 26 as established. Order 50 separately has seven remaining even energies {52,54,56,58,60,62,64} at that snapshot; later independent work there can reduce this set without affecting this theorem. The new calculations leave no omitted energy for 51 through 99. No upstream checker or prize receipt follows from this finite and analytic join.
