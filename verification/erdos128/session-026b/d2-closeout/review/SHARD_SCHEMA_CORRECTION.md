# Exact original shard-report schema correction

The coordinator author found a concrete interface mismatch before activation. Original reader0c0701aee264452fd47730e7698c1b79136daef2 stores `strict_compile_kernel_pairs` and `named_axiom_targets` inside `strict_proof_authentication`; its separate stdout summary repeats those counts at top level. The preserved02141424 reader incorrectly read two report fields at top level and would therefore reject the genuine original report.

The corrected reader changes only these two accesses to their existing nested location. The required values68/404, equality with the original embedded bundle authentication, later independent source/count checks, and derived24-shard totals are unchanged. The original shard reader is unchanged.

`verify_original_shard_schema.py` derives the exact producer dictionary keys from the pinned original Python AST. It demonstrates both missing fields in the old consumer and no missing direct fields in the corrected consumer. Inverse replacement restores the entire02141424 reader byte-for-byte. It creates no synthetic proof report and executes no original parser, native checker or artifact.

The prior34 focused metadata/transport/refusal cases exercised functions whose source bytes are unchanged by this correction; their actual tested reader hash remains02141424 in the preserved result. They were not relabelled as a new execution of the corrected reader. The new exact-schema regression and renewed independent source review bind the corrected reader34f2dcfb. Actual final receipt authentication remains pending.
