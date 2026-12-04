# A verified restricted-family theorem

**The additional pair-sum coverage assumption is essential to the theorem's
scope:** a translate of every sum of two distinct, non-antipodal directions from
D must lie in P. This work does not establish that condition for arbitrary
Erdős104 configurations and does not prove the unrestricted conjecture.

`StructuredFamilies.lean` is a standalone bundle with nine targeted Mathlib
imports and no local-module imports. It copies the complete non-import text of
the three verified helpers without modification, then adds the integration
proofs. `structured-families-provenance.json` records the original source hashes,
copied-body hashes, and successful integrity comparison. The three original
helper files remain unchanged.

## Finite result

`Erdos104Research.structured_family_card_square_le` works in any two-dimensional
real inner product space V. Let P, C, D be finite subsets and x a vector. Its
hypotheses are exactly:

1. Every d in D has norm one.
2. Every c in C has at least three distinct p in P with p−c in D.
3. Whenever a,b lie in D, a≠b, and a+b≠0, the point x+(a+b) lies in P.

It concludes the natural-number inequality

\[
9|C|^2 \le 4|P|^2(|P|+1).
\]

The unit-vector condition makes the admissible contacts unit-distance contacts.
C is the selected finite family of centers described by these hypotheses; no
claim is made that it contains every qualifying unit-circle center for P.

The proof combines `3|C|≤|P||D|` with `|D|(|D|−2)≤2|P|`. It handles truncated
natural subtraction using `d≤(d−2)+2`, which gives
`d²≤d(d−2)+2d≤2n+2d` entirely in natural numbers. Only then does it cast to the
reals and apply the already verified numerical bound. No positivity hypothesis
on |P| or |D| is added; empty and small finite sets are included.

## Sequence result

`Erdos104Research.structured_families_isLittleO_sq` takes sequences Pₙ,Cₙ,Dₙ and
translations xₙ satisfying the same three explicit conditions for every n,
together with |Pₙ|=n. It proves exactly

```lean
(fun n : ℕ => ((C n).card : ℝ)) =o[Filter.atTop]
  (fun n : ℕ => (n : ℝ) ^ 2)
```

The directions and translation may vary with n. The numerical square bound is
uniform, so its existing little-o consequence applies directly.

## Verification and provenance

The single integration check passed on 2026-12-04 at 07:02:07Z, after 164.09
seconds of compilation. It used Lean 4.33.1, `autoImplicit=false`, and
`warningAsError=true`, and returned exit status zero with no warnings or stderr.
Both end-to-end declarations have independent axiom reports containing only
`propext`, `Classical.choice`, and `Quot.sound`. All twelve copied helper reports
show the same standard axiom set.

The complete command, pinned repository commits, Lean version, stdout, source
hash, and exit status are in `structured-families-checker-receipt.json`. The
verified bundle SHA256 is:

```text
d1a082e40fe92a587247aa5290cf4a685ae94b02f71e6add52dcc9b3518f7261
```

The source contains no proof placeholders or custom axiom declarations. The
successful runner held the shared compile lock in its Python parent and released
it normally after the check. No upstream PR or new problem claim was created.

Mathematical source: Mpouralntinio, Left to Solve note759244, 2026-11-30.
Formalization, numerical consequences, and integration: math-fleet worker w15.
