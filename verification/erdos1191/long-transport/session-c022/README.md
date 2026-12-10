# Exact finite long transport of weighted mixed edges

Session `sess-20261210-0111-c022`; original mathematics from W96, session3727, e7c4 section 3, and polarized-9c42 section 4. This packet formalizes the exact transport following the verified finite weighted-incidence inequalities (38)–(39).

For actual marked endpoints `a < c < z < t`, put `p = z-a`, `r = t-c`, and sort them as `q = (min p r, max p r)`. `LongMixedTransportC022.lean` proves positivity, strict output order, representation of both labels, exact distance preservation, endpoint-product weight preservation and an inverse recovering all four original marks. Its 11 public theorems also retain the low endpoint bound and exact physical interval.

`LongMixedWeightC022.lean` defines the actual mixed-edge domain as increasing low pairs paired with tagged increasing remote pairs at positive gap distance at most K. Its 8 public theorems include:

```text
mixedWeight J P R w K
  = sum_{q in longPairs J P R K} w(b(q.1)) * w(b(q.2)).
```

The input retains every remote tag. Recoverability and remote gap uniqueness make the image map injective, so the image sum loses no multiplicity. The concrete marked-block theorem derives remote uniqueness from consistency, marks and block disjointness. It retains the necessary low-before-remote separation, without an extra Remote cutoff.

If low marks are at most H, remote endpoints lie in (B,C], and H<=B, each output satisfies `B-H < q.1 < q.2 <= C`, positive represented lower endpoints at most H, and `0 < Nat.dist q.1 q.2 <= K`. It need not lie above H; that would require a stronger separation premise.

## Exact verification

Both new files compiled with warnings treated as errors against Lean 4.33.1, FormalConjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. All 19 named axiom reports use only subsets of propext, Classical.choice and Quot.sound. The final image-sum module passed standalone `leanchecker --verbose lemmas.LongMixedWeightC022`, exit 0 with empty stderr. Exact commands, outputs, source/object hashes and unchanged dependency hashes are preserved here. Geometry compilation was captured as combined tool output; separate geometry stderr and duration were not recorded. Weight compilation and kernel replay have separate complete streams and timings. The independent final review binds both exact new sources and all six earlier dependencies.

Compile the six existing dependency modules in the order documented in [the weighted-incidence packet](../../weighted-incidence/session-c022/README.md), followed by `LongMixedTransportC022` and `LongMixedWeightC022`, using the pinned Lake environment with the math-work root appended to LEAN_PATH. Each compile uses `lean -DwarningAsError=true -R <math-work-root> -o <module>.olean <source>.lean`. Raw receipts give the actual paths. Compiled objects are not committed.

## Remaining mathematical limitation

These two finite obligations are complete and released. They do not close registered H2 or Erdős1191(i). The collision argument guarantees offsets larger than the range covered by the existing isolation theorem. Even the exact transported product-weight identity does not itself yield positive normalized endpoint weight at the larger output horizon. A new quantitative transfer, multiplicity estimate or multiscale argument is still required. No new upstream filing is made for these research helpers.
