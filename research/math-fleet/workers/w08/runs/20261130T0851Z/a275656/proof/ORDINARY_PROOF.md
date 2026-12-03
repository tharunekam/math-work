# A275656 finite H1: explicit ordered-witness certificate

The candidate establishes exactly the registered finite leaf:

```lean
∀ n : ℕ, n ≤ 200 → 0 < n →
  ∃ k x y z : ℕ,
    x ≤ y ∧ y ≤ z ∧
      4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n
```

The original implication, both ordering constraints, all natural-number domains, and the displayed expression are preserved. In particular, z keeps its distinct role outside the power-of-four factor. The candidate imports `OMAReductions.R_oeis_a275656_R1` and declares only `OMA.solution : OMA.R_oeis_a275656_R1.H1`.

## Finite argument

`witnesses.json` contains one explicit tuple (k,x,y,z) for every n from 1 through 200. Direct integer checks verify x≤y≤z and the exact equality for all 200 rows.

The complete finite search uses 0≤k≤3 and 0≤x≤y≤z≤14. The expression is at least 4^k, so k≥4 would contribute at least 256. It is also at least z², so z≥15 would contribute at least 225. The ordering bounds x and y by z. There are 680 nondecreasing triples from the 15 values 0 through 14, hence 4·680=2,720 tuples in the search. The standalone generator traverses them lexicographically and keeps the first representation of each required n.

Both endpoints are explicit:

- n=1: (k,x,y,z)=(0,0,0,0), giving 4⁰·1+0=1.
- n=200: (1,0,0,14), giving 4·1+196=200.

No witness coordinate is required to be positive; zeros are permitted. The n=0 implication is vacuous because its premise is 0<n. Inputs beyond 200 are excluded by the original upper bound.

The Lean proof derives 1≤n by ordinary `omega`, applies `interval_cases n`, and supplies 200 literal four-tuples. Each branch uses ordinary `norm_num` to prove both ordering inequalities and the equality. The Python enumeration is not trusted by Lean. No additional resource setting, native evaluator, `sorry`, or axiom appears in the candidate.

## Source and verification

The frozen proof has 10,751 bytes, SHA-256 `848cdb678bf9e127d6b3fa5df1ddd28a5dd88aca65934efe1669603adaef1aa0`, and Git blob `32e868cd2bc45ad7e32ad61b4cd17186292ef291`. Publish it as `proofs/oeis-a275656.R1.H1.lean`.

The statement/reduction pin is `0359fcdc807047ee0eda3b5c83418506e3ac8874`. Exact preserved blobs are `09b71544e25514078575e140b5f17aac66acd2fd` for the reduction and `442aa152831527e61c04486d538399adb43536d7` for the parent statement. Admission verified the same prerequisite bytes at the unchanged official checker. The later proof checkout identity is maintained separately by the controller.

The original unmodified static lint returned exit 0, `ok: true`, the exact H1 target/import/theorem, and no errors. Its raw result and exact input bindings are preserved in `LINT.json` and `LINT_BINDING.json`; `run_static_lint.py` reproduces the local check with the original cached blobs and sealed in-memory data staging, without a Lean invocation.

Independent review checked all 200 rows, reconstructed the entire source and literal guard, and separately covered the range by inverse-residual enumeration. That method produced 55 different valid witnesses. Review evidence is preserved under `../a275656_review/`.

The existing reduction and recorded finite assertion are credited to **@dogaozden**. This certificate makes no mathematical novelty claim. **Actual hosted Lean/checker acceptance remains pending.** The controller handles immutable proof/request commits, runtime verification and publication. H2 and the unrestricted parent remain separate obligations; the candidate does not invoke the parent's existing placeholder.
