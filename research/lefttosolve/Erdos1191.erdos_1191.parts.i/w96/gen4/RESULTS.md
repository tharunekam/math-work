# Erdős 1191(i) research results

The original conjecture remains open. The finite coefficient is exactly one through horizon ten. Each subsequent bound below comes from one explicit tuple meeting every dyadic cap through its listed horizon.

| Horizon | Upper bound | Marks | Distinct positive gaps |
|---:|---:|---:|---:|
| 11 | 352937/294912 | 2,049 | 2,098,176 |
| 12 | 45055/28672 | 4,097 | 8,390,656 |
| 13 | 331759/147456 | 8,193 | 33,558,528 |
| 14 | 34593209/11534336 | 16,385 | 134,225,920 |
| 15 | 217102093/50331648 | 32,769 | 536,887,296 |

Each published tuple has a canonical input, deterministic reconstruction, exact rational rank table and independent enumeration of every difference and unordered sum including doubles. H13, H14 and H15 also have a separate bitset replay.

The corrected prefix build passed 26 declarations in ten modules, including the equivalence for an arbitrary prescribed prefix. A separate build passed the Sidon-union criterion and two quarter-arc lemmas. A third run checked four permanent-survivor lemmas, two protected-recursion results and the diagonal-delay lemma. Together these three source-matched receipts cover 37 distinct declarations. The quantitative density and full completion builds are still open.

- [Finite witnesses at H11 and H12](finite/README.md)
- [H13 tuple and replay](finite/H13/README.md)
- [H14 tuple and replay](finite/H14/README.md)
- [H15 tuple and replay](finite/H15/README.md)
- [Independent H13–H15 bitset checks](finite/bit-replay/README.md)
- [Finite-field verification of all three witnesses](finite/field-check/README.md)
- [H10 one-product certificate](packed/README.md)
- [First kernel pass of the packed product lemmas](receipts/packed-initial-audit.json)
- [Uniform finite-prefix insertion](UNIFORM-PREFIX.md)
- [Overlap with a perfect difference set](PERFECT-DIFFERENCE-OVERLAP.md)
- [Polynomial modulus estimates](METRIC-DILATION.md)
- [Localized gap obstruction](LOCALIZED-MODULAR-GAPS.md)
- [Prescribed-prefix Lean audit](receipts/prescribed-prefix-audit.json)
- [Quarter-arc Lean audit](receipts/quarter-arcs-initial-audit.json)
- [Permanent survivors and protected recursion Lean audit](receipts/extended-perfect-audit.json)
- [Counting Lean audit](receipts/range-count-audit.json)
- [Arbitrary prescribed prefixes and terminal windows](arbitrary-horizon/PREFIX-AND-TERMINAL-WINDOW.md)
- [Exact affine slope](EXACT-AFFINE-SLOPE.md)
- [Real example and integer rounding](real-obstruction/REAL-SHELL-OBSTRUCTION.md)
- [Initial Lean audit](receipts/prefix-initial-audit.json)
