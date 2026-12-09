# Kernel-checked colorings for ten and eleven large lines

The Erdős 19 census works with 13 vertices. It chooses a distinguished point outside the support of the large lines. Each coloring assigns colors to every large line and every remaining pair. Two incident lines receive different colors.

| Large lines | Geometries | Line-color assignments | Lean declarations |
| --- | ---: | ---: | ---: |
| Ten | 5,401 | 298,222 | 169 |
| Eleven | 2,494 | 139,664 | 78 |

The original Windows Lean 4.33.1 kernel accepted every listed coloring with a palette of 13. W632 supplied the model tables. W18 regenerated each coloring, reordered each assignment for the packed checker, and compiled all 124 proof modules with warnings treated as errors. The 247 audited declarations use only propext, Classical.choice, and Quot.sound. Connecting a general line family to one of the listed models requires a separate geometric coverage argument.

Each rank directory includes the generated Lean sources, commands, exact stdout and stderr, exit status, kernel version, and the full list of original artifact member hashes. To verify the original artifact against the archived records, download the corresponding artifact as original.zip beside verify.py, and run python verify.py. The supplementary source-and-receipt ZIP preserves every original artifact member except compiled .olean cache files.

[Ten-line checker run](https://github.com/tharunekam/math-work/actions/runs/48173448962) · [Eleven-line checker run](https://github.com/tharunekam/math-work/actions/runs/48176294640)
