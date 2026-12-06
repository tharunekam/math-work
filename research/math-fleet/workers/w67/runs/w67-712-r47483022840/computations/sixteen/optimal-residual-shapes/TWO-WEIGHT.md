# Two distinguished colours in the 273-edge, 76-arc residual

For each of the 225 optimal orientations of the 105 supplied fifteen-colour representatives, fix any two distinct colours of masses x and y. Give all thirteen others the same mass z. The accepted ordered weight is at most 5(x+y+13z)³/9 for every nonnegative x, y and z. Boundary equality occurs at (0,2,1) or its transpose in 241 of the 23,625 orientation/pair cases.

The primary calculation uses the ordinary degrees of the two colours, their codegree, their in- and outdegrees, and the two possible directions between them. The ordinary edge monomials have multiplicity six. An arc from i to j has monomial of multiplicity three with a squared mass at i. Swapping the two selected colours leaves 184 distinct forms. Each record in two-weight-273-76.json includes the nine counts, frequency, polarized tensor, and subdivision statistics.

Substitute x = 13X and y = 13Y. The stored integer tensor evaluates to six times the gap between 5(x+y+13z)³ and nine times the accepted weight. Nonnegative tensor entries imply nonnegativity everywhere on the positive orthant. The primary calculation covers the orthant by five simplicial cones, subdivides by midpoints where needed, and uses 6,616 cells of maximum depth four. An independent direct expansion reads all accepted ordinary triples and arcs for every selected pair. It confirms all tensor coefficients and frequencies and certifies the same inequality using three initial cones and 2,956 cells of maximum depth three.

## Reproduce

Place 273-76.txt and 273-76-all-orientations.tsv from the residual-shape and ordinary threshold packets in the working directory. Run from this source directory:

```sh
python two_weight_residual.py 273-76.txt 273-76-all-orientations.tsv > replay.json
cmp replay.json two-weight-273-76.json
python check_two_weight_source.py 273-76.txt 273-76-all-orientations.tsv replay.json > direct.json
cmp direct.json two-weight-direct-receipt.json
python generate_cubic_checker.py
```

The helper request specifies an integer cubic checker and the evaluated 184-entry corpus. The final helper relates these forms to the degree-count polynomial. The exhaustive enumeration of orientations and extraction of tensors from the recorded masks are supplied as independently reproducible native computations. The helper request records candidate Lean sources. A clean receipt from the pinned Lean toolchain establishes their kernel status separately. This finite result permits two independent distinguished weights and a common mass on the other thirteen colours.
