# Triangular dependence of signed forcing

In Jones's signed Taylor recursion, the coefficient of order `n` depends only on path coefficients with index strictly below `n`. This holds for every natural order, every rational value of the sign parameter, and arbitrary lists of time polynomials. Consequently, appending any list of entries to a prefix of length at least `n` preserves the order-`n` coefficient.

The proof uses the positive compositions in the original definition of `forcing`. Each composition of `n` used there has at least two positive parts. Each part is therefore strictly less than `n`. The positional arguments and both differentiated velocity arguments read only at those indices. Applying this theorem to the original signed paths gives the same order-two through order-six force equalities for both signs, using the already checked prefix calculation at each order.

The underlying trees, rational normalization, composition generator and force definition are JD Jones's, licensed under the adjacent MIT notice. This supplement proves the arbitrary-list dependence theorem and its five finite specializations. Its Lean input is extracted from the previously checked 27,160-byte `FullSignedDirichlet.lean` with SHA-256 `e32a07c99d390a54df3201296e77a58c0c1d1e50b171bbc707557706e276de25`.

Run this command from the present directory with Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

```sh
python replay.py build --lean /path/to/lean
```

The replay compiles the original arithmetic definitions, the five original prefix certificates, both new Lean files, and starts a fresh Lean process to import all eight new conclusions and print their axiom dependencies. The exact full rigidity result is checked separately by the W100 catalog builds.
