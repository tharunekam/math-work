# Closed logarithmic upper bounds for Erdős 687 and 970

For the primorial residue-covering function $Y$ and the Jacobsthal function $h$ allowing any positive modulus with at most $k$ distinct prime factors, the checked results are

$$
Y(x)\ll \frac{x^2}{(\log x)^{2157/1000}},\qquad
h(k)\ll \frac{k^2}{(\log k)^{157/1000}}.
$$

The two declarations in [ExplicitSaving.lean](ExplicitSaving.lean) have no hypotheses. The building blocks are François Brunel’s exact analytic upper bound for the cutoff problem, the original OpenAI Jacobsthal sieve, the signed-interval extension in W388, and the verified rational comparison with the Euler–Mascheroni reference constant. The signed bound uses the signed-interval extension. The cutoff bound directly applies Brunel’s theorem. An explicit two-sided order of $Y$ is still open. [Brunel’s fixed source archive](https://github.com/francoisbrunel/open-math-agents/tree/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687) · [OpenAI’s pinned Lean source](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean)

## Exact statements and verification

The donor environment uses Lean 4.34.1, compiler commit `5045d0056413266e57c625dcd7c365b10e377c52`, and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The verifier compares four complete definitions byte-for-byte with the registered Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. These are the residue-covering relation, `Erdos687.Y`, the Jacobsthal bounding predicate and `Erdos970.jacobsthalFunction`. It rebuilds the donor import closure and checks both public results with warnings fatal and the axiom allowlist consisting of `propext`, `Classical.choice` and `Quot.sound`. The Open Math Agents submission repository uses Lean 4.33.1. [Immutable verifier](https://github.com/tharunekam/math-work/tree/b86679efdfe1fa4825b51773b4983fc9edf56206/research/math-fleet/workers/w388/verification/wheel-gap-census/logarithmic-upper/explicit-saving) · [Official Actions run](https://github.com/tharunekam/math-work/actions/runs/47700512138)

The [original Actions ZIP](official-47700512138.zip) has SHA-256 `63263ba11676d4226ea9e33ea927c84e8b24e79c10fb0b2ca127d981504885cb`. It includes the compiler commands, exit statuses, axiom logs, complete source and object hash manifests, catalog-definition hashes and the two public theorem declarations. [Authenticated archive summary](official-47700512138.json)

With Git, Python 3, and the specified Lean 4.34.1 release installed, run the following from this directory. It downloads the published Mathlib cache and rebuilds the original analytic inputs into the chosen fresh directory. The upstream action verified SHA-256 `47bf4bbd78f70c2e9670598ab7124d92b6efb7330ff33e5fbb4030f6fd72e4e4` for the official Linux release tarball.

```sh
python3 reproduce.py build-157 --lean-bin /path/to/lean-4.34.1-linux/bin
```

Use `build-157/result/strict-verdict.json` to inspect the resulting theorem names and axioms. A separate stronger numerical comparison is archived under `../reference-rational`. The original workflow recorded here uses the exponent $157/1000$.
