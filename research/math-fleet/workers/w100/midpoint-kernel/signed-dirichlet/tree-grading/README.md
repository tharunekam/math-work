# Homogeneity of the signed jet paths

A jet tree's degree counts its connection tensors, including differentiated tensors. The initial direction has degree zero. Multiplying the connection parameter `σ` by any nonzero rational `r` multiplies each term on a tree of degree `d` by `r ^ d`. Lean proves equality of the entire lists, including tree order, time powers and normalized coefficients. The proof covers arbitrary sequences of recurrence orders and arbitrary initial paths transformed by the same rule.

For the midpoint, the positive and negative parameters give the multiplier `1 + (-1) ^ d` on the positive branch. Every odd-degree coefficient vanishes and every even-degree coefficient doubles. The argument treats every tree, time power and path index. It uses the fact that sorting the spatial arguments preserves the sum of their degrees, that a product adds one connection node, and that term collection and the Dirichlet inverse commute with nonzero rescaling.

The original quartic result contains three degree-two trees. The sixth-order result contains seven degree-two and twenty degree-four trees. The modular kernel proof also checks all five positive and negative forcing tables against the rescaling rule, together covering 161 rows.

The standalone file includes JD Jones's MIT license. Its only import is `Init.Data.Rat.Lemmas`. It uses the W165 endpoint-parity identity. The modular source archive checks the same results against the existing W100 extraction of Jones's entire polynomial algebra. The geometric rigidity theorem has a separate whole-file verification workflow.

Run the standalone verification with a pinned Lean 4.33.1 binary.

```sh
python verify.py --lean /absolute/path/to/lean --result standalone.json
```

To replay the modular check, unpack the accompanying archive in the same directory.

```sh
tar xzf tree-grading-modules.tar.gz
python verify.py --lean /absolute/path/to/lean --mode modular --result modular.json
```
