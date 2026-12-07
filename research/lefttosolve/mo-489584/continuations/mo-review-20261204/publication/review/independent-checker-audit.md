# Independent checker audit for MO 489584

The unmodified official checker at `lefttosolve2/open-math-agents@99839054c29110708f13622505603148c3f1a808` accepted `OMA.solution : type_of% @OMA.S_mo_489584.main`. The raw verdict reports `ok: true`, proof polarity, and zero errors. The final kernel report lists exactly `propext`, `Classical.choice`, and `Quot.sound`. Upstream submission and merge have separate records.

I independently inspected the original ZIP, recomputed the hashes below, and compared its extracted files with the launch inputs and the frozen source transformation audit. GitHub reports successful completion of attempt 1 of run 47399804221 and job 145274860787 on commit `93bd5c2f86ce80e0a8cafa18157a33dccf1e8f05`. [Actions job](https://github.com/tharunekam/math-work/actions/runs/47399804221/job/145274860787)

| Object | Bytes | SHA-256 |
| --- | ---: | --- |
| Original Actions artifact 15874054041 | 93,159 | `9cc3f79c5aaaefa778f14b53551ee85a0a37d1bbeb41ef63e1cff166d21ca624` |
| Submitted proof | 258,958 | `7e87f9ba618b39fbf9ae7ffb985af7da00c2fa92d1e9696ca4c7fce6d675a5c1` |
| Registered statement | 1,974 | `445c58dcf872bdf39f7e880dce8f3639a6d9b78fa49d82325dbb33c6c071bdb9` |
| Original verdict | 2,164 | `87254c042f95c70c140c4a6a037b5a85db3433e1c70fd2c51bac12d013648238` |

GitHub's artifact digest matches the downloaded ZIP. All 36 archive entries passed CRC and extraction comparisons. The original SHA256SUMS manifest lists each of the other 35 files exactly once, with matching hashes. The archive's proof and statement match the launch copies byte for byte. Their Git blob IDs are `626a2f95e832ec5415e23dc886b2709c1a22da69` and `a8ebae40168d79b9e4967653916a8150b6326c22`. The recorded precheck and postcheck source sizes and digests agree. [Actions artifact](https://github.com/tharunekam/math-work/actions/runs/47399804221/artifacts/15874054041)

The before and after snapshots for all 11 trusted checker and policy files match byte for byte. Every recorded Git blob agrees with its launch pin. The two runtime snapshots likewise match, including all nine package revisions and the Lake manifest digest. The compiler identifies itself as Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Formal Conjectures was `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib was `0df444a360eaa60ab8c11dca51a86af692955474`. The recorded Lake configuration diff adds the OMAStatements library.

The original linter returned the exact registered declaration and exited 0 in 1.016 seconds. From `/home/runner/work/math-work/math-work/checker`, the driver invoked the following command.

```sh
bash tools/check.sh proofs/mo-489584.lean /home/runner/work/math-work/math-work/results/verdict.json
```

The checker exited 0 in 23.394 seconds within the 3,150-second driver limit. Its outer stdout and stderr are empty. The raw verdict log contains nine tactic-style warnings followed by the unique nonce and terminal axiom report.

```text
OMA_AUDIT_6bd9d1c9def5d530f5cbacaed9d250a5
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every archive member digest, checker snapshot, runtime revision, and command result is recorded in [the machine-readable audit](independent-checker-audit.json).
