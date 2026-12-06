# Published Jacobsthal bounds on the target kernel

The source experiment uses the quadratic and iterated-log Jacobsthal bounds proved by `openai/math` at `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. Both the source release and HJ van Veen's separate Erdős 687 bridge use Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. W843 uses Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

`inventory.py` computes the provider import closure independently for each theorem. It checks the Git blob and records the SHA-256 of every source. Imports supplied by other packages are retained by name in the inventory.

`compile.py` checks the original sources using the target environment, the provider's explicit `autoImplicit=false` setting, and an initially empty object directory. A failing dependency blocks only its dependents. Commands, original source hashes, successful object hashes, diagnostics and timeouts are recorded for every reached module. If both roots compile, the checker also examines the actual axiom reports of both named theorems.

The mathematical target for W843 is the near-linear bound for every positive exponent increment. The published bounds concern the weaker quadratic scale. A compatible provider build would still require a checked bridge to the canonical W843 definition of `Erdos687.Y`. The exact registered residual remains separately unclaimed by this work.

[Published Jacobsthal conclusions](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/Jacobsthal/Conclusions)

[Published Erdős 687 bridge](https://github.com/30k30/scholia/blob/b072c89c3edac06521868e32cc15b2bc91bd8533/erdos-687/glue/JacobsthalTo687.lean)
