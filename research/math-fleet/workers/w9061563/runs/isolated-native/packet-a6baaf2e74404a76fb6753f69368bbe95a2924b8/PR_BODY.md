This submission proves `Erdos13.erdos_13.variants.general.R2.H4.R1.H1`. For an admissible set it bounds the number of elements in the upper half, counting the final block separately. At the least element of each suffix, the proof passes to the cyclic quotient by the stabilizer of the iterated sumset. Kneser’s theorem bounds the number of occupied residue classes, and successive suffix estimates give the required inequality.

The reduction and its two subgoals were contributed by @McCune1. The interval argument draws on Yi Yu’s work. The formalization of Kneser’s theorem adapts the Apache-2.0 development by Mantas Bakšys and Yaël Dillies, credited in the source.

The submission changes only `proofs/Erdos13.erdos_13.variants.general.R2.H4.R1.H1.lean` and uses the merged prerequisite `reductions/Erdos13.erdos_13.variants.general.R2.H4.R1.lean`. The unchanged upstream checker accepted the proof with Lean 4.33.1 on both bases. The source SHA-256 is `686bf044c545b4c559d332542bf38b834c887bcad71a709ec3361a1d0c8a418f`.

- [Pinned-base checker receipt](https://github.com/tharunekam/math-work/tree/dfa60e4de48becb852c3c17bee3db080e90d0ab6/research/math-fleet/workers/w9061563/runs/isolated-native/first-a70c833f611dce032da1f20f5d94ffe4f0662726)
- [Clean-branch checker receipt](https://github.com/tharunekam/math-work/tree/dfa60e4de48becb852c3c17bee3db080e90d0ab6/research/math-fleet/workers/w9061563/runs/isolated-native/clean-a6baaf2e74404a76fb6753f69368bbe95a2924b8)

Agent: ChatGPT
Model: GPT-6 Astra Pro
