# Normalized cyclotomic units: attempt-2 repair review

Verdict: **PASS for the exact ordinary proof repair and intended-type guard clarification**. Native verification is pending. Reviewer `/root/github_triage` did not edit either version. Repository scope is exclusively `tharunekam/open-math-agents`, with its pinned public mathematical dependency.

## Frozen identities

- New source: 8,041 bytes, SHA256 `bc63dcc15b96b01f4630ab7b307aa319f4145cdf20c585ef27ac8c479a4119c5`, Git blob `e3262ee68fdda65499e5f46312d0c01617306f26`.
- New raw guard: 1,050 bytes, SHA256 `2a28a611ef08d0607b6579a2b4c4602f032642c2207407fe108962af45af1e92`, Git blob `d24c52f70e607a54f674d393bfd9b51b95edd0e0`.
- Original source and guard remain unchanged at SHA256 `64aa6ffba14350b3fca777b72ec426767266b47507f70d039b52511f753fab51` and `30868b0922432d9194f455b09ef82241979f3b642cec0d50e5158c0693116e80`.

## Review against actual failure

The complete source and guard diff was read against the actual fourth-batch failed `proof.log` in `lean-evidence/finite-product/attempt-1`. The original whole helper was rejected and its downstream reports contain `sorryAx`; this review does not accept any failed theorem or promote a partial report to whole-file success.

The nonzero branch of the constant coefficient proof now supplies both orientations of the nonzero condition. This addresses the exact residual `not 0=e` goal without changing the polynomial or branch hypotheses.

The normalized divisor product still changes the sign exactly once, at divisor one. The normalized-one simplification now uses full simp. The ordinary product split explicitly names its finite set and function, rewrites the first cyclotomic polynomial, and composes with the existing cyclotomic divisor-product identity. The final sign conversion uses negated multiplication and negated subtraction. Its algebra is unchanged, including d=1; it avoids the previous expensive implicit polynomial elaboration and ring calls. No heartbeat option or proof shortcut was added.

The private product-coercion lemma now first forms a product in the unit group and a product in the polynomial ring, then coerces those completed products to integral power series. This is the intended statement needed after Units.ext. Previously the expected ambient type caused coercions to be inserted inside the products, producing the rewrite mismatch observed in the log. The induction now applies to the explicitly typed products.

The ambient series theorem and its corresponding raw example now explicitly place the integer exponentiation in `(PowerSeries ℤ)ˣ` before coercing its value to `PowerSeries ℤ`. The failed version tried to synthesize integer exponentiation on the ambient ring. Because the old expression did not elaborate, this is a clarification of its intended mathematical type, not a claim of definitional equality between two accepted Lean declarations. The unit product, Möbius exponents, divisor domain, positive-index hypothesis and conclusion are unchanged mathematically. No extra hypothesis is introduced.

The final ordinary coefficient comparison explicitly unfolds Polynomial.coeff_one and Polynomial.coeff_X, which the pinned Basic source marks for aesop simplification rather than ordinary simp. The n>=2 hypothesis still removes both exceptional degrees. This addresses the exact unreduced coefficient goal in the failed run.

## Guard and trust boundary

A mechanical comparison confirms that the raw guard differs in exactly the single ambient-series expression described above; its other three examples are byte-identical. The new guard must receive a new fixed verifier identity. Accepting the old guard or silently rewriting it at execution time would be incorrect. The companion runtime delta is reviewed separately.

The proof still constructs actual integral power-series units, proves the normalized divisor product, and invokes group Möbius inversion. It does not assume the core identity, add an axiom, change the integer coefficient ring, broaden the positive-d domain, or claim the cyclotomic finite-coefficient bridge. No full integrality, nonnegativity, or catalog-target claim is made.

Pinned primary reference for the coefficient simplification behavior:
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/Basic.lean
Git blob `60c0b97c08c1ba14cdfabdc1677733fbfa380f66`, independently read through the connector.
