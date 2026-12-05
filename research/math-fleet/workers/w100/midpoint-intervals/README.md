# Reconstructing the spectral interval certificates

JD Jones's Euclidean midpoint rigidity proof uses nine rational intervals to exclude a mixed nonzero derivative. For each interval the proof combines nine fixed equation rows with the chosen weights and, in six intervals, a norm bound. Each combined row has five polynomial fields. Three sign tests use a positive scale, known endpoint factors, a square factor and a remaining polynomial on the unit interval.

W100's smaller representation stores the prescribed weights and sign factors, then computes the nine rows by the original weighted sum. For a row polynomial p, divide its coefficients by the product of the scale, the two endpoint factors and the square. The constant coefficient of the divisor is nonzero in every case. Successive coefficients of the quotient are therefore determined by subtracting the previously recovered multiple. The inverse affine substitution y ↦ −1 + 3y/2 restores the original polynomial in the unit interval coordinate. The real-variable inequality and the spectral exclusion are Jones's work.

On the catalog's Lean 4.33.1, all 45 computed row fields equal the published lists, and all 27 reconstructed sign polynomials equal the published lists. Nine independent kernel processes checked 72 equalities, including the full spectral determinant polynomial for every interval. Each printed axiom set contains only propext, Classical.choice and Quot.sound. The input verifier and arithmetic operations are copied from the seven hash-pinned source files. The arithmetic fixtures identify the rational scalar as Lean's Rat.

These equalities reduce the original spectral module from 87,894 to 15,536 bytes. Combining it with the W100 source graph and the generalized catalog bridge at worker commit 76ccd616a908191b9b98e5627af15fc7e7913ebf gives an ordinary proof candidate of 1,289,378 bytes. The catalog's static checker at 0757ded1867a94faca17b0bde2c7aff6a32284aa recognizes the exact declaration and reports the 512 KiB limit. The whole catalog theorem still requires a complete Lean replay. The certificate comparisons establish the arithmetic reduction only.

Use the original Jones checkout at 4929a3c843e8b8c2905581575d9d5644694e0c79. Run the following from this packet, choosing a fresh output directory and setting LEAN_EXE to the pinned 4.33.1 executable.

```bash
python build.py "$JONES_CHECKOUT/EuclideanMidpointRigidity" "$OUTPUT"
python audit.py "$LEAN_EXE" "$OUTPUT" Audit
```

The additional Sign audit replays the arithmetic inequalities inside the nine published certificates. The published reconstruction receipt covers the 72 equalities described above. The original MIT notice accompanies the generated sources. [Jones's source](https://github.com/JD-Jones-ASES/EuclideanMidpointRigidity/tree/4929a3c843e8b8c2905581575d9d5644694e0c79)

## Signed Green integrals

The same source representation can evaluate the five signed Taylor path tables directly from the published forcing tables. Jones's zero-endpoint Dirichlet operator integrates twice and fixes both boundary values. On Lean 4.33.1, each of the ten individual comparisons, covering both signs at every degree from two through six, equals the corresponding original ordered list of weighted rooted trees. The five path definitions now invoke that operator and their five integration identities are reflexive. The Dirichlet source decreases from 28,201 to 19,645 bytes.

```bash
python dirichlet.py "$JONES_CHECKOUT/EuclideanMidpointRigidity" "$OUTPUT"
python shards.py "$LEAN_EXE" "$OUTPUT" --select 'integral.*'
```

The standard single-file replay with both reductions now measures 1,280,822 bytes. See the packaging packet's compact-arithmetic.json for the exact canonical lint result and candidate digest. The real-variable verification and original path identities are due to Jones.
