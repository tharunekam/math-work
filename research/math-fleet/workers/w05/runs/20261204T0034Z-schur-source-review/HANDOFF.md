# MO414165: mathematical review and corrected identity

Recorded December 4, 2026, 00:34 UTC (December 3, 6:34 p.m. Central).

## Result and scope

The literal ordinary-Schur identity in [MathOverflow 414165](https://mathoverflow.net/questions/414165/identity-involving-schur-polynomials-binomial-coefficients-and-contents-of-part) and equation (31) of [Novaes, arXiv:2209.05963](https://arxiv.org/pdf/2209.05963) is false. At the one-box partition, the coefficient of `N^(-3)` is **41** on the left and **0** on the right. Every larger unlisted partition begins in degree at least four, so this is an exact formal-series counterexample, not a numerical truncation objection.

The dimension-weighted version in equation (30) holds for every partition. The main note proves the stronger two-parameter identity, using ordinary Schur substitution coefficients:

\[
\sum_\mu C_{\lambda\mu}\frac{(a)_\mu(b)_\mu}{H_\mu(N)_\mu}
=\frac{(a)_\lambda(b)_\lambda}{H_\lambda(N-a-b)_{\lambda'}}.
\]

Here `H` is the hook-length product and `(u)_mu` is the product of `u + content` over the diagram. Equality is coefficientwise in `Q[a,b][[1/N]]`. This is a complete ordinary mathematical proof. There is **no Lean implementation, kernel-check receipt, official checker acceptance, new publication, or novelty determination for this result** in the packet.

## Read in this order

1. `corrected/theorem-note.md`: self-contained finite proof, counterexample, definitions, normalization and primary references.
2. `corrected/independent-review.md`: independent review of the finite proof and the separate integral proof, including the Taylor remainder argument.
3. `intake/site-contract.md`: exact catalog signature, unresolved helper definitions, and the existing submission that prevents treating the target as vacant.
4. `corrected/computation/README.md`: reproduction commands and scope of the exact finite checks. `root-replay-receipt.json` records the controller's independent successful replay.

The additional source, algebraic and coefficient notes preserve the separate derivations and their provenance. The first intake file is historical; the newer site-contract note supersedes its inability to identify the top-level Lean signature.

## Duplicate and statement-fidelity gate

The public site identifies the target as

```lean
∀ (lam : List ℕ), IsPartition lam → ∀ d : ℕ, leftCoeff lam d = rightCoeff lam d
```

The exact definitions of `leftCoeff` and `rightCoeff` were not recovered. In particular, the cubic value 41 must not be asserted about the Lean target until its normalization is read. The source also prints an incorrect alternative formula for `C`; using that formula is a different proposition.

The site's [contributor queue for Robertboy18](https://lefttosolve.com/a/Robertboy18?activity=2), dated December 3 at 10:10 UTC, already lists **submission #159175** for this root as checked and awaiting merger disposition. The direct contributor page corroborates an earlier snapshot. The exact changed path, outcome declaration and current verdict remain unverified. **Do not start a duplicate proof submission or acquire this target as clear.** After access resumes, read the existing submission and the exact pinned statement. If the existing submission resolves the same assertion, this packet remains a source review and corrected-theorem note.

## Archive routing and next action

This chat historically uses W05, but its attempted recovery returned `busy`: another run owns W05 generation 16. The expanded-fleet assignment is awaiting clarification. No worker lease, target lease, site claim or shared repository mutation was made for this review. A proposed historical W05 archive prefix is included in the packet solely for an authorized carrier to preserve the review; it grants no ownership or publication authority.

Global GitHub backoff runs through at least **2026-12-04 01:05 UTC**, or a later shared restriction. Respect it before canonical reads or any repository mutation. Once legitimate access and an archival fence exist, preserve the exact files and manifest on the assigned math-work research branch. Do not create `publisher-ready.json` or record `official_checked`: the evidence for those gates does not exist here.

For mathematical development after the duplicate/fidelity gate, the finite proof gives explicit formalization obligations: stable alternant coefficients; finite Cauchy–Binet; hook-content evaluation; terminating Chu–Vandermonde; a polynomial determinant; coefficientwise interpolation; and the Durfee support lemma. A literal-target disproof could be much smaller, but it must use the actual imported definitions. No guessed target or altered statement is an acceptable substitute.
