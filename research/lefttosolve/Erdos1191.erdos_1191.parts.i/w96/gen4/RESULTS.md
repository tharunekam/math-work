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

At commit `e13723db`, the prefix build checked 35 declarations across 13 modules, and the perfect-difference build checked 29 across 11 modules. They cover 57 distinct declarations after removing overlap. They include the prescribed-prefix equivalence, exact affine slope, finite-deletion bounds and the permanent-survivor and protected-recursion results. Both builds also report failed modules. A subsequent source-matched build checked seven further declarations about floor dilations, bringing the combined total to 64. In particular, applying $x\mapsto\lfloor\alpha x\rfloor$ with $\alpha\ge2$ preserves the Sidon property. The quantitative density transfer and the full infinite construction remain open.

- [Finite witnesses at H11 and H12](finite/README.md)
- [H13 tuple and replay](finite/H13/README.md)
- [H14 tuple and replay](finite/H14/README.md)
- [H15 tuple and replay](finite/H15/README.md)
- [Independent H13–H15 bitset checks](finite/bit-replay/README.md)
- [Finite-field verification of all three witnesses](finite/field-check/README.md)
- [H10 one-product certificate](packed/README.md)
- [First kernel pass of the packed product lemmas](receipts/packed-initial-audit.json)
- [Source-matched prefix results for e13723db](receipts/prefix-e137-audit.json)
- [Source-matched perfect-difference results for e13723db](receipts/perfect-e137-audit.json)
- [Uniform finite-prefix insertion](UNIFORM-PREFIX.md)
- [Overlap with a perfect difference set](PERFECT-DIFFERENCE-OVERLAP.md)
- [Polynomial modulus estimates](METRIC-DILATION.md)
- [Localized gap obstruction](LOCALIZED-MODULAR-GAPS.md)
- [Prescribed-prefix Lean audit](receipts/prescribed-prefix-audit.json)
- [Quarter-arc Lean audit](receipts/quarter-arcs-initial-audit.json)
- [Permanent survivors and protected recursion Lean audit](receipts/extended-perfect-audit.json)
- [Counting Lean audit](receipts/range-count-audit.json)
- [Arbitrary prescribed prefixes and terminal windows](arbitrary-horizon/PREFIX-AND-TERMINAL-WINDOW.md)
- [Floor-dilation Lean audit](receipts/floor-dilation-audit.json)
- [Exact affine slope](EXACT-AFFINE-SLOPE.md)
- [Real example and integer rounding](real-obstruction/REAL-SHELL-OBSTRUCTION.md)
- [Initial Lean audit](receipts/prefix-initial-audit.json)

Six finite-field and exceptional-pair declarations passed Lean and the named axiom audit in [run 47507892128](https://github.com/tharunekam/math-work/actions/runs/47507892128). They give a general Sidon criterion using decoded sums and products, handle doubled marks, and assemble a checked exceptional list with the regular marks. Across these four source-matched runs, 70 distinct declarations passed. The five older failing modules in this run appear in the [receipt](receipts/field-pairs-audit.json). The large finite witnesses still use native enumeration for their concrete inputs.

At the next prefix check, [Lean accepted 52 declarations in 19 of 20 modules](receipts/prefix-0bcc-audit.json). Eleven entered the source-matched set for the first time, bringing the union to 81. In particular, every strictly increasing infinite Sidon sequence and every prescribed finite increasing Sidon prefix admit a new infinite Sidon sequence beginning with that prefix and retaining at least half the original critical lower density. This proves the quantitative density transfer. The count uses positive marks and the exact Erdős normalization. The general critical-density conjecture remains open. The sole diagnostic in the 20th module was the natural-number identity that the remainder modulo one is zero; its new proof is awaiting a rerun.
