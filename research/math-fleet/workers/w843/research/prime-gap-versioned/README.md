# Exponent-pair proofs on Mathlib 0df444a3

The registered reduction uses four analytical estimates. The two shorter exponent-pair files in this directory use the pinned target library’s explicit circle norm, the compatibility of finite sums with embeddings, and the natural-to-integer cast into the reals. The candidate also uses the shared zero-density proof. The original uncompressed, shorter and public target file digests are recorded in the manifests.

Two original native standalone runs exposed the circle-norm failures even in modules unreachable in the failed modular build. Seven analytical modules have exact proof adaptations. Two other modules replace the deprecated lemma spelling for membership in a set defined by a predicate. Every edit is pinned to the original provider blob, and each standalone occurrence has a source position.

Run `python3 reconstruct.py RESEARCH_DIRECTORY OUTPUT_DIRECTORY` to recreate all five files. The stock checker verifies both changed children. The three other members use the exact source hashes of their original stock runs on the same base.
