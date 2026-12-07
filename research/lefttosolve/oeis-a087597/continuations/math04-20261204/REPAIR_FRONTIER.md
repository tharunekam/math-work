# Quartic coefficient search and degree-six extensions

The registered question asks whether infinitely many triangular numbers \(m\) have triangular adjacent-digit difference \(D(m)\). It remains open. This checkpoint extends the exhaustive search in one family of quartic input polynomials and tests two ways of extending partial quartic matches to degree six. [Original problem](https://oeis.org/A087597) · [Previous construction results](CONSTRUCTION_FRONTIER.md) · [Previous archive merge](construction-publication-receipt.json)

## Quartic inputs through linear coefficient 100,000

For the strict denominator-three plateau with centered input \(R=r_0+r_1X+r_2X^2+r_4X^4\) and cubic triangular output index \(S\), no identity has normalized \(1\le\lvert r_1\rvert\le100{,}000\). At each signed coefficient the method reconstructs all remaining coefficients, including the terminal and output leading coefficient \(s_3\), without an imposed bound on their magnitudes. The new calculation covers the 9,400 admissible signed multiples of twenty with magnitudes above 6,000 in that interval. [Exhaustive construction](fresh-positive/quartic-linear-construction.md) · [Extension results](quartic-linear-extension/RESULTS.md)

| Primitive \(\lvert r_1\rvert\) | High signed choices | Central choices | Positive odd terminal choices | Exact terminal equations | Identities |
|---|---:|---:|---:|---:|---:|
| 1–6,000 | 100,512 | 932,346 | 24,537 | 2 | 0 |
| 6,001–100,000 | 2,458,868 | 106,510,264 | 2,656,474 | 0 | 0 |
| **Combined** | **2,559,380** | **107,442,610** | **2,681,011** | **2** | **0** |

The author recorded successful exit statuses and empty stderr for all 96 new intervals. Independent review compared the 96 original status files and outputs against the archived bundle, verified every source hash, recomputed the coverage and totals, and replayed both endpoint batches. [Independent verification](independent/quartic-linear-extension-review.md) · [All 96 embedded records](quartic-linear-extension/extension-complete.json) · [Standalone verifier](quartic-linear-extension/verify_bundle.py)

## Extending a partial quartic match

The extension searches start from the **24,537** upper matches in the earlier \(1\)–\(6{,}000\) run. Those profiles satisfy the old groups at positions 3 through 6 and the earlier construction's filters; their old terminal and first two groups need not have matched. Write \(Y=2S+1\), and let \(K=10^b\). Both proposed extensions have degree-six centered input with second-highest exponent four and degree-five output index. This is a different degree profile from the sextic-input, quartic-output obstruction in the earlier frontier. [Input-profile audit](independent/quartic-to-sextic-review.md) · [Earlier degree partition](pell/output-degree-partition.md)

**Constant lower terms.** Take \(R'=A+KX^2R\), \(Y'=V+KX^2Y\). For each upper profile and relevant digit choice, group 5 and the required oddness of \(V\) fix the only possible \(b\). Group 6 then determines all possible signed odd \(A\). Across the 24,537 profiles, 34,100 positive-odd \(V\) occurrences and 170 signed-odd \(A\) occurrences passed those stages. None satisfied the new terminal equation. The search imposes no independent bound on \(b,A,V\). [Derivation](fresh-positive/quartic-to-sextic.md) · [Receipt](fresh-positive/quartic-to-sextic-results.json) · [Independent review](independent/quartic-to-sextic-review.md)

**Nonzero linear lower terms.** Take \(R'=A_0+A_1X+KX^2R\), \(Y'=V_0+V_1X+KX^2Y\). Group 7 determines finitely many possible ratios \(A_1/K\). Groups 1 and 5 determine a single rational candidate for the remaining scale at each upper choice and terminal. Two distinct scopes were exhausted. [Derivation and algorithms](fresh-positive/quartic-to-linear-sextic.md) · [Independent review](independent/quartic-to-linear-sextic-review.md)

| Old upper profiles | New terminals covered | Result |
|---|---|---|
| All 24,537 profiles | 60 recorded terminal states, with both signs of \(A_0\) | Two decimal scales survived. Both failed group 2, and no identity remained. |
| First 135 profiles, from \(1\le\lvert r_1\rvert\le200\) | Every possible terminal and both signs of \(A_0\) | The scale equation gave \(V_0\le242{,}922{,}499\) and \(\lvert A_0\rvert\le768{,}188{,}391\). A scan of all 384,094,196 positive odd magnitudes retained 66 terminal rows. No extension survived. |

The first region uses the previously verified terminal list. The second uses its own derived terminal bound and exact scan. Neither computation tests the general degree-six family. Independent review reproduced the two group-2 discrepancies and the complete bounded-terminal scan using a freshly compiled enumerator. [Fixed terminal data](fresh-positive/cubic-terminal-100m.json) · [Two exact candidates](fresh-positive/quartic-to-linear-sextic-exact-scales.json) · [All-terminal receipt](fresh-positive/linear-sextic-all-terminal-001-200.json) · [Scanner source](fresh-positive/quintic_terminals.cpp)

To reproduce the all-terminal calculation from the archived sources, run the following commands from the archive's `fresh-positive` directory.

```sh
g++ -O3 -std=c++17 quintic_terminals.cpp -o .quintic-terminals
python -B linear_sextic_terminal_bound.py 1 200 --scan
```

The registered infinitude statement still requires a proof. The checkpoint contains ordinary mathematics and exact arithmetic. It records no new Lean run, official checker verdict, publisher-ready proof or canonical upstream merge. [Exact file list](repair-frontier-allowlist.txt) · [Content manifest](repair-frontier-manifest.json)
