# Boundary saturation for the real correspondence

The new Lean source contains eleven theorem proofs and eleven requested axiom reports. Its native check remains pending. An independent sparse integer-polynomial replay verifies all six polynomial certificates with zero residual terms.

On the Frey curve with `r²=5`, the exact identity is

```text
(v+rA) C = s S
```

Here `C` is the original correspondence and `S` is the explicit polynomial defined in `saturatedCorrespondence`. The two equations are equivalent whenever `s≠0` and `v+rA≠0`. Every generic point of the original correspondence with `s≠0` satisfies `S=0`.

At the positive boundary point `(s,v)=(0,rA)`, the polynomial evaluates to `4(r+1)(5A²−3Bz)`. Over a characteristic-zero domain its vanishing forces `3Bz=5A²`. If `B≠0` in the field, the finite boundary abscissa is `5A²/(3B)`. This equation also retains the case `B=0` as an explicit necessary condition.

At the conjugate boundary point `(0,−rA)`, the original correspondence equals `2r(r+1)Az`. A nonzero `A` therefore forces `z=0`. The ordinate denominator is `−2rA`, the numerator at `z=0` is `20A²`, and the actual second-ordinate formula evaluates to `−rA`.

The full normalization and divisor push-pull construction remain pending. These identities provide the local equations and finite boundary conditions needed for that construction.

## Reproduction

Run `node replay.cjs CORE NORM SATURATION` with the three exact source files identified in `replay.json`. The first two inputs are `FiveRealCorrespondencePolynomials.lean` from commit `e8945c3a858570846b39516d2ea1895fcf94082a` and `FiveRealCorrespondenceNorm.lean` from commit `b076682d25de93be24bfdfa48a47119c02cc4372`. The third input is the new saturation source. The script checks each complete source digest, parses the polynomial definitions and verifies the displayed linear-combination expressions.

The Lean import chain includes `FiveRealCorrespondenceBoundary.lean` from commit `3b075e814b10e7e00f8f7e9615b17bd33ad90679`.
