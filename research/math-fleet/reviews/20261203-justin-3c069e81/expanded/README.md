# Prize catalog priority screen

The catalog snapshot is `TheJustinSunPrize/awards` main at `f6ef7124a8569d2549c2614c6cf64e8da9b32d5e`. The screen used publicly advertised pull-request tip refs from the same repository on 2026-12-03. `pr-heads.tsv` is the fixed input. Its whitespace-separated fields are the tip commit SHA, decimal PR number, and full tip subject. Its SHA-256 is `6a055dcc4043a0ef7e591a6a6cf13171949d51b4ac8728e6fd84fb74ad0d9b29`.

## Replay

Keep `pr-heads.tsv` beside `screen.py`. The program accepts any local awards clone containing the pinned commit and uses `git show` to read the catalog directly from that commit. From the directory containing the script, run the command below and replace the clone path with your own.

```sh
python screen.py /path/to/awards
```

By default the program writes `screen-results.json` beside the script. Use `--out /path/to/output.json` to choose a different destination. The JSON lists every Solved/Lean No row, its title, its eligibility field, and all matching refs with SHA and subject. A replay with an explicit output path reproduced its SHA-256, `929e0b1d6769733b24d93b3ff31df4d89e808668036409e4f74f52b52ab5037f`, byte for byte. To regenerate the tip list from the separately retained bare repository containing the ref snapshot, run the following in its parent directory.

```sh
git -C prs.git for-each-ref --sort=refname --format='%(objectname) %(refname:lstrip=3) %(subject)' > pr-heads.tsv
sha256sum pr-heads.tsv
```

The refs were fetched with `git fetch --quiet --depth=1 --filter=tree:0 https://github.com/TheJustinSunPrize/awards.git '+refs/pull/*/head:refs/heads/pr/*'` into an empty bare repository. A fresh fetch may differ by date. The matching expression is `(?i)\bjsp[-_ ]?0*([1-9]\d*)\b`. It asks only whether a tip names the numeric identifier. The screen does not inspect all PR bodies, comments, historical tip subjects or code. Subject mentions can be corrections, rejections, mis-mappings, duplicate evidence, or narrow lemmas. Neither a hit nor a miss establishes valid priority. `pr-commits.txt` is a secondary human-readable listing that combines refs when they share an identical tip.

## Findings

5,111 refs have 5,077 unique tip commits. 289 of the 292 catalog rows marked Solved/Lean No had a matching tip subject. The remaining three are JSP-001058, JSP-001067 and JSP-001070. Each already has explicitly partial formalization in the catalog. Their missing scopes are respectively uniform bounds on all planar polynomial vector fields of each degree, the full collection of atomic ionization estimates, and Grothendieck's homotopy hypothesis for every coherator in the selected convention. All three catalog records say independent mathematical review of the published solution claim remains pending. No short computation overcomes these gaps.

102 of the 292 rows are in the assigned range JSP-000400 through JSP-000699, all with prior mentions. Primary sources in the public `plby/lean-proofs` repository at `8822f7ddef30fadbd92e1c6ab4ed897af356af5e` contain problem-specific formal developments across this range. The presence of Lean source, a named conclusion, and an attribution establishes a priority lead rather than a personal kernel replay. Two recurring screening errors are equating JSP and Erdős indices, and treating the absence of an `ErdosN.md` description as absence of the `ErdosN.lean` file. For example Erdős 501, 599, 721 and 730 have Lean sources despite missing Markdown descriptions. An independent source-evidence report for 10 targets at https://github.com/TheJustinSunPrize/awards/issues/44 gives its actual theorem for JSP-000465 as `Erdos180.compactnessCounterexample_bigO` in `Erdos180/Quantitative.lean`. One PR links an unrelated `Erdos465.lean`.

## First-formalization exclusions

- JSP-000301 (Erdős 365, first subquestion). The 12167, 12168 nonsquare consecutive powerful integers are an easily formalizable finite disproof. The Formal Conjectures `erdos_365.parts.i` proof and prize claims including #13 predate this investigation. https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/365.lean
- JSP-000598 (Erdős 730). A single pair of central binomial coefficients with the same prime factor set answers the weaker catalog paraphrase. The stronger original infinitude result already has public Lean declarations `erdos_730_consecutive` and `erdos_730` in the pinned `plby` source. https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos730.lean
- JSP-000690 (Erdős 834). Li's 9-vertex example satisfies 3-uniformity, minimum degree 7, and vertex/edge criticality for weak 3-coloring. The prize catalog selects that chromatic interpretation. The paper also resolves the separate transversal interpretation. The finite construction has multiple earlier Lean submissions (e.g. #35, #126, #717). https://arxiv.org/abs/2512.24850 and https://github.com/TheJustinSunPrize/awards/issues/126
- JSP-000513 (Erdős 632). A finite graph that is 4-choosable but not (8:2)-choosable answers the universal doubling question. The pinned file already states `erdos_632_counterexample` and `not_erdos_632`. https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos632.lean
- JSP-000404 (Erdős 504). The absence of a file under that number in `plby` is insufficient. PR #5592 identifies an externally hosted full-target source for Blumenthal's minimax-angle classification and supplies its pinned commit. Other submissions such as #5131 explicitly cover only a conditional final classification. https://github.com/TheJustinSunPrize/awards/pull/5592
- JSP-000610 (Erdős 742). Das and Fox's all-order result supersedes the sufficiently-large result of Füredi. A public verification of the Lean proof, including the equality classification, predates this search. https://arxiv.org/abs/2610.39032 and https://ademb10.com/claims/murty-simon

## Open finite-witness possibilities

JSP-000550 (Erdős 677) asks for distinct least common multiples of every two disjoint positive-integer intervals of equal positive length. One collision would disprove this at full scope. Several small lengths and highly structured families have already been excluded, with further partial reports dated 2026-11-30. Failing to find a collision up to a bound cannot complete the original question. https://www.erdosproblemaday.com/problem/677

JSP-000569 (Erdős 699) asks whether, for `1 ≤ i < j ≤ n/2`, the greatest common divisor of the two binomial coefficients `C(n,i), C(n,j)` has a prime factor at least `i`. A single witness to the contrary would settle it. Prime factors equal to `i` count. The published primary computational report for `n ≤ 100,000` found no counterexample. https://www.erdosproblems.com/forum/thread/699 and https://api.scinet.pub/f/76626b5c-caf4-4c69-bb03-4507e376a274

JSP-000691 (Erdős 835) asks whether there exists `k > 2` and a `(k+1)`-coloring of the `k`-subsets of a `2k`-element set such that every `(k+1)`-subset sees all colors. One such coloring would settle the question. Small values have been excluded. The reported next candidate `k=16` has 601,080,390 vertices in the corresponding Johnson graph. https://www.erdosproblems.com/forum/thread/835

For w08, JSP-000056 (Erdős 19) is a genuine finite-counterexample question. A simple linear hypergraph on `n` vertices that needs more than `n` colors for its hyperedges answers the original question negatively. All `n ≤ 12` and all sufficiently large `n` are known positive. Recent work includes some `n=13,14` families and offers no counterexample. This is a difficult original open problem. https://doi.org/10.4007/annals.2023.198.2.2 and https://mathdiscoveries.org/results/erdos-faber-lovasz-small-n

None of these four has a known easy witness. This screen did not establish an available first-formalization reward, construct a mathematical proof, or initiate a public claim. Exact novelty requires independent evidence and prize-team review.
