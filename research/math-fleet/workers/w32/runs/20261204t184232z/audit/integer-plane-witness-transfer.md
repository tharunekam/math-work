# Concrete positive planar witnesses and general integer transfer

Verified by the pinned [run 47438727944](https://github.com/tharunekam/math-work/actions/runs/47438727944). Source SHA256 f3bd4a216c83462a1cfaa0dab267aa32b9c457c573a34916fa92ca26e56dfca8. All 259 declarations passed with zero Lean errors or warnings; [receipt](../checks/run-47438727944/README.md).

The verified theorem proves that the actual Euclidean cross-distance set of any two finite integer-coordinate masks is exactly the image of their integer squared-distance palette under the real square root. Nonnegativity makes that map injective on the palette. Combining this with the already verified trimming result makes integer mask certificates usable directly in the canonical minimalCrossDistances definition.

Two positive configurations from the inverse-spectrum search are included as literal finite sets, with closed Lean proofs of both cardinalities, disjointness and equality of their entire squared-distance spectra. The verified consequences are minimalCrossDistances of the real plane at 16 at most 7, and at 18 at most 8. Proofs use ordinary kernel reduction for the closed arrays; they do not rely on the external search code or a machine-code oracle. The exhaustive whole-integer-plane *maximality* of these fixed spectra remains a separately reviewed computational result, not one of these Lean theorems.

These are finite upper bounds. Neither supplies the unbounded family needed by the exact root.
